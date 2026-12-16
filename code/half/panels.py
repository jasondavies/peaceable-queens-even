"""Read the two collections of exact prices. Each @ line names one panel."""
from functools import cache
import lzma
from pathlib import Path


def load(name, count):
    raw = lzma.decompress(Path(__file__).with_name(name+'.txt.xz').read_bytes()).decode('ascii')
    first, *parts = raw.split('@')
    entries = dict(s.split('\n', 1) for s in parts)
    if first or len(entries) != len(parts) or len(entries) != count:
        raise ValueError('missing or duplicate price panel')
    return entries


@cache
def balanced():
    return load('balanced', 31)


@cache
def other():
    return load('other', 124)
