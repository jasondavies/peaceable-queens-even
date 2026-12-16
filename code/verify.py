#!/usr/bin/env python3
"""Replay the proof chapters from this checkout. No network or Python packages."""
from argparse import ArgumentParser
from difflib import unified_diff
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import lzma
import os
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
CODE = ROOT/'code'
FLAGS = ['-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror', '-pedantic',
         '-fsanitize=undefined', '-fno-sanitize-recover=all']
PY = [sys.executable, '-B']
CHAPTERS = ('lean','catalogue','half','local','orientation','transport')


def check(condition, message):
    if not condition:
        raise ValueError(message)


def inventory():
    paths = set()
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = ROOT/name
        check(path.resolve().is_relative_to(ROOT) and name not in paths, name)
        check(path.is_file() and sha256(path.read_bytes()).hexdigest()==digest,
              f'SHA-256 mismatch for {name}')
        paths.add(name)
    files = {str(p.relative_to(ROOT)) for d in (ROOT/'lean',CODE) for p in d.rglob('*')
             if p.is_file() and '__pycache__' not in p.parts}
    files.update(str(p.relative_to(ROOT)) for p in (ROOT/'paper').rglob('*')
                 if p.suffix in ('.tex','.bib','.sh','.pdf'))
    files.update({'README.md','lean-toolchain','.gitignore'})
    check(paths==files, f'Unlisted or missing files {sorted(files ^ paths)}')
    print(f'[OK] SHA-256 of {len(paths)} files',flush=True)


def run(*args, data=None):
    return subprocess.check_output(args, input=data)


def equal(actual, path):
    expected = path.read_bytes()
    if actual != expected:
        diff = unified_diff(expected.decode().splitlines(),actual.decode().splitlines(),
                            fromfile=str(path),tofile='replay',lineterm='')
        raise ValueError('\n'.join(list(diff)[:40]) or f'byte mismatch {path}')


def build(name, tmp, *extra):
    exe = tmp/name
    subprocess.run([os.environ.get('CXX','g++'),*FLAGS,*extra,name+'.cpp','-o',exe],check=True)
    return exe


def chapter(name, mode, tmp):
    os.chdir(CODE/name)
    full = mode=='verify'
    def script(file, *args):
        return run(*PY,file+'.py',*args)
    if name=='half':
        flow = build('flow',tmp)
        log = (script('bounds',flow)+script('challenge',flow,mode)
               +script('checks',flow,mode))
    elif name=='local':
        clips = build('clips',tmp)
        log = script('coarse')+script('windows')+script('checks',clips,mode)
    elif name=='catalogue':
        log = script('attain',mode)+script('guards')+script('classify')+script('templates')
        exe = build('literal',tmp)
        bad = subprocess.run([exe,'26'],capture_output=True)
        check((bad.returncode,bad.stdout,bad.stderr)==(2,b'',b''),'bad mode accepted')
        p = subprocess.run([exe,mode],check=True,capture_output=True)
        rows = tmp/'cells.txt'
        rows.write_bytes(p.stdout)
        log += p.stderr+script('summary',mode,rows)
    elif name=='transport':
        stars = build('stars',tmp)
        log = script('project',stars,mode)+script('border',mode)
    else:
        raise ValueError(name)
    equal(log,Path(mode+'.log'))
    if name=='half':
        selected = [s for s in log.splitlines() if b'total ' in s or b'recomputed' in s]
    elif name=='catalogue':
        selected = [s for s in log.splitlines() if b'templates 580' in s or b'literal boards' in s or b'polygon areas' in s]
    elif name=='local':
        selected = log.splitlines()[-3:-1]
    else:
        selected = [s for s in log.splitlines() if b'exceptional pairs' in s or b'strip tests' in s]
    print(b'\n'.join(selected).decode(),flush=True)


def orientation(mode,tmp,scalar):
    here = CODE/'orientation'
    os.chdir(here)
    for name in ('profiles','pairs','defaults','rows','active'):
        file = name+'.txt'
        raw = (lzma.decompress(Path(file+'.xz').read_bytes()) if name in ('defaults','rows','active')
               else Path(file).read_bytes())
        (tmp/file).write_bytes(raw)
    exe = build('check',tmp,*(['-DSCALAR'] if scalar else ['-march=native']))
    os.chdir(tmp)
    def compare(submode, data=None):
        return run(exe,'defaults.txt','rows.txt',submode,data=data)
    def paths(*args):
        return run(*PY,here/'paths.py',*args)
    equal(compare('fast'),here/'sample.log')
    if mode=='verify':
        # The fast path takes the candidate list as an input. Full
        # verification regenerates it before any projections are read.
        records = []
        for step,count in [('baseline',b'both default profiles'),
                           ('verify',b'custom rows 0 through 10103 pairs 51050460')]:
            print(f'  Replaying {step} comparisons',flush=True)
            data = compare(step)
            check(data.endswith(b'[CERTIFIED] '+count+b'\n'),'incomplete comparison scan')
            records.extend(s for s in data.splitlines(True) if s.startswith((b'E ',b'S ')))
        equal(b''.join(records),Path('active.txt'))
        if not scalar:
            os.chdir(here)
            exe = build('check',tmp,'-DSCALAR')
            os.chdir(tmp)
            equal(compare('fast'),here/'sample.log')
    data = compare('project',paths('inputs'))
    check(sha256(data).hexdigest()=='f5f4d0c640546ea08764669d1affcb2d8c97238836ff0358cf7f9547a572e7c8',
          'projected cuts differ')
    Path('projections.log').write_bytes(data)
    log = paths()
    equal(log,here/'paths.log')
    print(b'\n'.join(log.splitlines()[-2:]).decode(),flush=True)
    sample = run(*PY,here/'crosscheck.py',*(['--fast'] if mode=='fast' else []))
    equal(sample,here/('cuts_'+mode+'.log'))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode',nargs='?',default='fast',choices=('fast','verify'))
    parser.add_argument('chapters',nargs='*',metavar='chapter',help=', '.join(CHAPTERS))
    parser.add_argument('--scalar',action='store_true',help='disable architecture-specific instructions')
    args = parser.parse_args()
    check(__debug__ and sys.version_info>=(3,10),'use Python >=3.10 without -O')
    names = args.chapters or CHAPTERS
    check(len(set(names))==len(names) and set(names)<=set(CHAPTERS),'invalid chapter list')
    os.environ.update(LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
    inventory()
    for name in names:
        start = time.monotonic()
        print(f'[{name}] {args.mode}',flush=True)
        with TemporaryDirectory() as tmp:
            try:
                if name=='lean':
                    subprocess.run([*PY,ROOT/'lean/proof_audit.py'],check=True,cwd=ROOT)
                elif name=='orientation':
                    orientation(args.mode,Path(tmp),args.scalar)
                else:
                    chapter(name,args.mode,Path(tmp))
            finally:
                os.chdir(ROOT)
        print(f'[OK] {name} in {time.monotonic()-start:.1f} s',flush=True)
    if args.mode=='fast':
        print('Fast checks passed. Run verify for exhaustive replay.')
    elif len(names)==len(CHAPTERS):
        print('All exhaustive replays passed.')
    else:
        print('Selected exhaustive replays passed.')


if __name__=='__main__':
    main()
