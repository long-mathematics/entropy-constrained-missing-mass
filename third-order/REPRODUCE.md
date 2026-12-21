# Paper II audit, 21 December 2026

The reviewed TeX source in the original saved ZIP had SHA-256 bc8e2fc1137210321e71c696f51dc034da58ac67fbf6e4788aec671878197ba9. The revised manuscript preserves the original standalone Section 9 bounds. The stronger inequalities are proved separately in review.tex. Compile each TeX file twice with pdfLaTeX. changes.diff identifies the manuscript edits.

## Bound checks

Use Python 3.11 or later with assertions enabled. No third-party modules are needed for the first two commands.

- python dual-cert.py
- python trial-cert.py
- python check-beta.py
- python check-profile.py

The last two are the earlier standalone manuscript checks. The last uses mpmath. The new scripts use decimal arithmetic with analytic error margins in the report. The files dual-log and trial-log record numerical results. The checks are not formally verified interval code.

## Search and sensitivity

Use NumPy and SciPy with OPENBLAS_NUM_THREADS=1. Run python recheck.py on the included test-*.npy arrays to reproduce recheck-log. The parameter vectors use the coordinate scaling in mult.py. Run python refine.py to regenerate all nine fits in a separate directory with mult.py, optimize.py and ray.py. This overwrites fitted arrays in that directory. Numerical optimizer versions may yield different local solutions. dual.py explores the scalar grid using ordinary floating point. Its output is not needed for checking the fixed dual certificate.

The single-ray fitted values are feasible numerical trials. No upper error for restriction to one rate or finite support is known. Use the explicit rounded three-tail trial and the separate scalar certificate for the outer inequalities.
