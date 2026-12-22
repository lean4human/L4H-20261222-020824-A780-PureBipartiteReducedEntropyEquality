import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open scoped BigOperators

noncomputable def pureBipartiteDensity {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  fun a b => C a.1 a.2 * star (C b.1 b.2)

noncomputable def reducedLeft {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun a b => ∑ j : Fin n, pureBipartiteDensity C (a,j) (b,j)

noncomputable def reducedRight {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun a b => ∑ i : Fin m, pureBipartiteDensity C (i,a) (i,b)

noncomputable def entropyTerm (z : ℂ) : ℝ := z.re * Real.log z.re

noncomputable def reducedEntropy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  -(A.charpoly.roots.map entropyTerm).sum / Real.log 2

noncomputable def spectralEntropy {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : A.IsHermitian) : ℝ := -(∑ i, h.eigenvalues i * Real.log (h.eigenvalues i)) / Real.log 2

noncomputable def pureFormationEntropy {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  reducedEntropy (reducedLeft C)

def wishpool_target_prop : Prop :=
  ∀ (m n : ℕ) (C : Matrix (Fin m) (Fin n) ℂ),
    0 < m → 0 < n → (∑ i, ∑ j, Complex.normSq (C i j)) = 1 →
    ∃ (hL : (reducedLeft C).IsHermitian) (hR : (reducedRight C).IsHermitian),
      pureFormationEntropy C = spectralEntropy hL ∧
      pureFormationEntropy C = spectralEntropy hR
