"""Restore the two large objects from the source distribution and verify SHA-256."""
from pathlib import Path
from hashlib import sha256
import gzip

ROOT = Path(__file__).resolve().parents[1]
NPZ = ROOT / 'kits/03-pads/collision/dyadic.npz'
STEP = ROOT / 'kits/04-monitors/layout/rack_8x8.step'
DATA = {
    NPZ: '005db3c8b01c41d05958288779d4e07bdd77ed785a3803c9a30502b9fb72152a',
    STEP: '12b403b666564fa2da3bb319eda318a82422656ad6ade31d0d193642cb806926',
}

def verify(path, data):
    if sha256(data).hexdigest() != DATA[path]:
        raise ValueError(f'Checksum mismatch for {path.name}. No existing file will be overwritten.')

def restore():
    for path in DATA:
        if path.is_file():
            verify(path, path.read_bytes())
        else:
            if path == NPZ:
                data = b''.join(path.with_name(path.name + f'.part{i}').read_bytes() for i in (1, 2, 3))
            else:
                data = gzip.decompress(path.with_name(path.name + '.gz').read_bytes())
            verify(path, data)
            with path.open('xb') as stream:
                stream.write(data)
            verify(path, path.read_bytes())
        print('SHA-256 OK ', path.relative_to(ROOT))

if __name__ == '__main__':
    restore()
