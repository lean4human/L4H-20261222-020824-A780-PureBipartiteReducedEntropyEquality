import Target

open scoped BigOperators Matrix Polynomial

private theorem left_gram {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℂ) :
    reducedLeft C = C * Cᴴ := by
  ext i j
  simp only [reducedLeft, pureBipartiteDensity, Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem right_gram {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℂ) :
    reducedRight C = (Cᴴ * C)ᵀ := by
  ext i j
  simp only [reducedRight, pureBipartiteDensity, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, mul_comm]

private theorem padded_roots_entropy (k : ℕ) (p : ℂ[X]) (hp : p ≠ 0) :
    (((Polynomial.X ^ k * p).roots).map entropyTerm).sum =
      (p.roots.map entropyTerm).sum := by
  have hzero : ∀ j : ℕ, ((j • ({0} : Multiset ℂ)).map entropyTerm).sum = 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => simp [succ_nsmul, ih, entropyTerm]
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hp),
    Polynomial.roots_X_pow, Multiset.map_add, Multiset.sum_add, hzero, zero_add]

private theorem entropy_gram_eq {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℂ) :
    reducedEntropy (reducedLeft C) = reducedEntropy (reducedRight C) := by
  have hpoly := Matrix.charpoly_mul_comm' C Cᴴ
  simp only [Fintype.card_fin] at hpoly
  have hsums := congrArg (fun p : ℂ[X] => (p.roots.map entropyTerm).sum) hpoly
  rw [padded_roots_entropy _ _ (Matrix.charpoly_monic _).ne_zero,
    padded_roots_entropy _ _ (Matrix.charpoly_monic _).ne_zero] at hsums
  rw [reducedEntropy, reducedEntropy, left_gram, right_gram, Matrix.charpoly_transpose, hsums]

private theorem entropy_eq_spectral {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.IsHermitian) : reducedEntropy A = spectralEntropy hA := by
  unfold reducedEntropy spectralEntropy
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp [entropyTerm, Function.comp_def, Finset.sum]

theorem wishpool_solution : wishpool_target_prop := by
  intro m n C _ _ _
  have hL : (reducedLeft C).IsHermitian := by
    rw [left_gram]
    exact Matrix.isHermitian_mul_conjTranspose_self C
  have hR : (reducedRight C).IsHermitian := by
    rw [right_gram]
    exact (Matrix.isHermitian_conjTranspose_mul_self C).transpose
  exact ⟨hL, hR, entropy_eq_spectral hL, (entropy_gram_eq C).trans (entropy_eq_spectral hR)⟩
