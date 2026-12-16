# Heat exchange in a sealed planar air gap

At 40 µm, heat exchange with two isothermal walls reduces the **magnitude of normal spring stiffness** by 24.5% at 12 kHz and 4.25% at 350 kHz relative to adiabatic compression. These are constitutive predictions for air, independent of the reflectance of the loaded stack.

## Derivation and literature check

Assume small signals with time dependence $e^{i\omega t}$, spatially uniform pressure perturbation $p$, equilibrium pressure $P_0$, full thickness $h$, and no lateral flow. With thermal conductivity $\kappa$ and diffusivity $\chi=\kappa/(\rho_0 c_p)$, the gas temperature perturbation obeys

$$
i\omega\rho_0c_p\theta=i\omega p+\kappa\theta'',\qquad
\theta(\pm h/2)=0,\qquad
\theta(z)=\frac{p}{\rho_0c_p}\left[1-\frac{\cosh(2sz/h)}{\cosh s}\right],
\qquad s=\frac{(1+i)h}{2\delta_T},\quad
\delta_T=\sqrt{\frac{2\chi}{\omega}}.
$$

Average the ideal-gas relation $\rho'/\rho_0=p/P_0-\theta/T_0$ across the gap. With $\gamma=c_p/c_v$, this gives

$$
C=\frac{\langle\rho'\rangle}{\rho_0 p}
=\frac{F}{\gamma P_0},\qquad
F=1+(\gamma-1)\frac{\tanh s}{s}.
$$

This agrees with [Attenborough, Materials 18, 54 (2025), Eqs. 5–6](https://doi.org/10.3390/ma18010054) after substituting $b=h/2$, $\mathrm{Pr}=\nu/\chi$ and conjugating for the opposite time convention. The paper's viscous dynamic density describes flow **along** the slit. Using that density for normal wall motion would require separate justification.

For a sealed gap, the closing velocity per pressure is $i\omega h C$ in the uniform-pressure model. Its real part is positive for the cases below. Stiffness per area is $1/(hC)$. As $h/\delta_T$ goes from zero to infinity, $F$ approaches $\gamma$ and 1 in the respective limits, giving isothermal and adiabatic compression.

## Numerical check

[Air at 20 °C and 1 atm, Table A–9](https://www.me.psu.edu/cimbala/me320/Links/Table_A_9_CC_Properties_of_Air.pdf) gives $\rho_0=1.204$ kg/m³, $c_p=1007$ J/(kg K), $\kappa=0.02514$ W/(m K), and $(\chi,\nu)=(20.74,15.16)$ mm²/s. Use $P_0=101325$ Pa and $\gamma=1.4$. Thermal and viscous penetration depths are 23.46 and 20.05 µm at 12 kHz, falling to 4.34 and 3.71 µm at 350 kHz.

| kHz | µm | Compliance ratio $F$ | Stiffness magnitude ratio | Stiffness phase |
|---:|---:|---:|---:|---:|
| 12 | 38 | 1.32837 − 0.13695i | 0.74883 | 5.89° |
| 12 | 40 | 1.31625 − 0.14462i | 0.75519 | 6.27° |
| 12 | 42 | 1.30355 − 0.15121i | 0.76202 | 6.62° |
| 350 | 38 | 1.04574 − 0.04572i | 0.95535 | 2.50° |
| 350 | 40 | 1.04344 − 0.04344i | 0.95754 | 2.38° |
| 350 | 42 | 1.04137 − 0.04137i | 0.95952 | 2.27° |

[thermal.py](thermal.py) uses an assumed diffusivity range of 20–24 mm²/s and retains gas inertia in a homogeneous transfer matrix with this effective compliance. At 40 µm and 343 m/s, $x=\omega h/c$ is 0.00879 and 0.25646 respectively. For perspective, a lossless rigid-backed layer's exact admittance exceeds its lumped approximation by $\tan(x)/x-1$, or 0.0026% and 2.25%. Those numbers illustrate finite thickness effects only. The effective matrix has no established error bound against a coupled thermoviscous boundary-value solution. Finite wall heat capacity, venting, lateral squeeze flow, roughness, and gas composition or pressure outside the assumed range also require separate bounds.
