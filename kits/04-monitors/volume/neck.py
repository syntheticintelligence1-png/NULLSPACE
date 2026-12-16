"""Uncoded W neck tests. Nominal or process corner. No inverse imports."""
from extensions import BASE,run
import csv
if __name__=='__main__':
    with (BASE/'neck.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['shape','factor','n','cells','open','loaded','force_self','sense_self','residual'])
        for n in (8,16):
            for name in ('clean','front','back','split','shift','wide','small'):
                for factor in (0.95,1.05):
                    row=run('W',0,n,neck=(name,factor))
                    row[1]=factor
                    print(*row,flush=True);w.writerow(row);f.flush()
