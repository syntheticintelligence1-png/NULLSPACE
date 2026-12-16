\head{20\quad / \quad UNCODED DEFECTS}{Detect a real loss of tungsten cross section}
This test needs no prescribed resistance increment or axial position. Use the single-active-pillar silicon geometry on page 17, with homogeneous full copper end caps and no high-conductivity material in the exterior collar. Work with the \emph{magnitude} of the loaded transfer for one acquisition. Keep the gain, fractional, fixed, pad and load bounds of page 6. Range faults and compliance failures give no verdict.
\sub{Theorem 6. A via-level screen with a gap}
Let $s(z)$ be conductivity integrated over the unit pillar cross section, in nominal tungsten units. In the 22-unit interior require $s\le1/0.95$. In the caps allow $\pm5\%$ resistivity about $1/k$ with $k=3.132$. For the nominal family require pointwise tungsten resistivity within $[0.95,1.05]$ throughout the interior.
 
The adverse family requires \emph{some} set of interior depths $D$ of total length four with
\[
 \frac{1}{4}\int_D s(z)\,dz\le\frac{0.40}{0.95} .
\]
For example, retain $3/8$ of the square in tungsten across a cumulative $8\,\mu$m and replace the rest by silicon. The surviving area may move or split. Allow additional losses elsewhere. Require a well-posed supported drive.
\par\smallskip\includegraphics[width=\linewidth]{neck.pdf}
\note{Left, axial sections with exaggerated width. The two cuts need not share a side. Right, upper limit for nominal (green), lower limit for the specified losses (rust). A common cut at 25.20 works across 40--60 dB.}
\call{\textbf{Decision.} A qualified magnitude above $25.20R_*=0.6804\,\Omega$ excludes the nominal via. At 40 dB the nominal upper reading is below 25.073, while every specified loss must exceed 25.330. A lower reading means compatible. An open or a clipped channel cannot pass as a qualified measurement.}
This localizes the violation to a pillar address, subject to the model. For a two-class array with individually floating neighbors, test one pillar at a time. The witnesses below have no support in neighboring pillars. Hence any number of these faults on distinct addresses is allowed, even through the common silicon. This requires separate access and an empty collar around each target. It gives neither axial location nor a unique cause in a broader family.
\head{21\quad / \quad PROOF OF THEOREM 6}{Control loading without a defect ceiling}
\eb{Step 1.} Use the axial potential of page 17 with slope magnitude $0.95/k$ in the caps, $0.95$ elsewhere and $0.95/0.40$ on $D$. The energy inside the pillar is no greater than the voltage drop, by the integral condition. Center it and extend across silicon. Poincar\'e on $[0,24]$ gives
\[
 P\le 5.4\cdot10^{-6}(16/3+6\cdot24^2/9)(0.95)^2(20+4/0.4^2)<0.086.
\]
The opposing flux is supported in the caps. Its energy bound $T=2.646/k$ on page 5 still applies. Thus $v=|V|\ge\Rea V\ge l=0.95(22+2/k+6)-0.086-T>26.2758$. For nominal material use the upper flux of (3) and the lower trial of page 17 to get $|Y|\le |V|\le U=1.05(22+2/k)+2.912/k$.
 
\eb{Step 2.} A severe defect has no assumed upper resistance. Write $A=B(q,q)$. Pair the flux for $q-i=-2t$ against the actual field driven by $q$. Its energy is bounded by $4T$ and the field energy by $\Rea A$. Reciprocity and Cauchy--Schwarz give
\[
 |A-V|^2\le4T|A|,\qquad |A|-v\le 2\sqrt{T|A|}\le |A|/2+2T .
\]
Consequently $|Z_{ss}|\le 2v+4T+C$, where $C=6400/3$ pays for both direct sense contacts. For $r\ge10^5$,
\[
 |Y| \ge \frac{rv}{r+2v+4T+C}
 \ge \frac{10^5l}{10^5+2l+4T+C}=:D_*>25.7128 .
\]
Both partial derivatives of the fraction are positive. Multiply $D_*$ by $(1-\alpha)(1-\epsilon)$ and subtract $F$. Multiply $U$ by $(1+\alpha)(1+\epsilon)$ and add $F$. The resulting outer bounds first touch at 36.4091 dB. This proves the stated gap.\en
\sub{Independent checks and instrumentation}
At $100\,\mu$A the tick is 27 nV. Require differential input at least 2.7 k$\Omega$, compliance 0.25 V, a 2 mV magnitude range and fixed error including rounding at most $0.27\,\mu$V. A $|z_e|$ limit of $1.08\cdot10^{-11}\,\Omega\,\mathrm m^2$ recovers the normalized contact bound. These are design gates for the simulated structure.
 
The 28 volume and 21 tetrahedral solutions gave 490 signed replays. Of 340 severe trials, 300 excluded nominal and 40 exceeded the receiver range. All 80 nominal trials remained compatible. Of 70 milder trials, 67 also remained compatible. At 681,408 tetrahedra the computed magnitudes were 22.325 nominal, 29.736 for one neck and 37.144 for two. The largest matched tetrahedral refinement change was below $0.28\%$.

