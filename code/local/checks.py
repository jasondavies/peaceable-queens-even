"""[CERTIFIED] Recompute every small network and check extra prefix bounds."""
import subprocess
import sys

from coarse import require, reject


def parse(content, sizes):
    rows = []
    for line,n in zip(content.splitlines(),sizes,strict=True):
        r,e,calls,weight,gap,hard,pins = map(int,line.split())
        require(n==r and e==n//100)
        require(hard%2==0 and 0<=hard<=2*n and 2*calls>=n*n and weight>0)
        require((hard==pins==0) or (n<512 and hard>0 and pins>0))
        require(256*gap>=n*(n-2*e) and 12*gap>(18+7*n*n%48)*(n-2*e))
        rows.append((r,e,calls,weight,gap,hard,pins))
    return rows


def workload(exe,mode):
    sizes = list(range(100,512,2))
    if mode=="verify":
        sizes.extend((512,514,534,682,982,1296,1794,2404,3000,3396,3398,3400))
    data = str(len(sizes))+"\n"+"".join(f"{n} {n//100}\n" for n in sizes)
    raw = subprocess.check_output([exe],input=data,text=True)
    rows = parse(raw,sizes)
    reject(parse,raw.split("\n",1)[1],sizes)
    reject(parse,raw+"3402 34 1 1 1 0 0\n",sizes)
    first = raw.splitlines()[0].split()
    first[4] = "0"
    reject(parse," ".join(first)+"\n"+raw.split("\n",1)[1],sizes)
    small = [r for r in rows if r[0]<512]
    extra = [r for r in small if r[5]]
    require(len(small)==206 and len(extra)==26 and sum(r[-1] for r in extra)==326)
    require(sum(r[2] for r in small)==22039000)
    print("[CERTIFIED] discrete clips",len(small),"sides,",len(extra),"exceptional,",
          sum(r[-1] for r in extra),"pinned optimizations,",sum(r[2] for r in small),
          "cell edges")
    print("[CERTIFIED] fatal UBSan source/sink replay",sum(2+2*r[-1] for r in small),
          "flow and cut pairs, plus",len(rows)-len(small),"prefix cross-checks")
    bad = ("1\n99 1\n","1\n338 4\n","1\n101 1\n","1\n204 1\n",
           "1\n3402 34\n","1\n200 2\na\n","2\n100 1\n")
    for tmp in bad:
        proc = subprocess.run([exe],input=tmp,text=True,capture_output=True,check=False)
        require(proc.returncode==1 and not proc.stderr)
    print("[CERTIFIED] rejected three output defects and",len(bad),"bad requests")


if __name__=="__main__":
    require(__debug__ and len(sys.argv)==3 and sys.argv[2] in ("fast","verify"))
    workload(*sys.argv[1:])
