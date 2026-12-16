"""Two nominal bulk gas cases from Paper 5. Pure Python 3.10+."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'kits/05-stack/engine'))
from readout import combined, layer_ids

def main():
    # Synthetic, closed, prequalified test only. See kits/05-stack/hardware.
    record = dict(mean=((-328172, 915730), (-991906, 126432)),
                  gauge_ok=True, mean_ok=True, slow_ok=True, closed=True, db=40)
    cases = [(None, 'AMBIGUOUS', (11,13)), (-1806607, 'UNIQUE', (11,)),
             (-924802, 'UNIQUE', (13,)), (-1330000, 'OUTSIDE', ())]
    for q, status, masks in cases:
        answer, ids = combined(998200, slow_ppm=q, **record)
        if (answer, ids) != (status, tuple(('gap', n) for n in masks)):
            raise RuntimeError((q, answer, ids))
        value='withheld' if q is None else f'{q/1e6:.6f}'
        print(f'{value:>10}   {answer:<11}', '  '.join(
            f'mask {m} {layer_ids(m)}' for _,m in ids))
    print('Synthetic test only. Hardware qualification remains open.')
if __name__=='__main__':
    main()
