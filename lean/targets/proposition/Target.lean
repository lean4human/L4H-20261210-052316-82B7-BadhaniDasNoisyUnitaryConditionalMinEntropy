import Mathlib

open scoped ComplexOrder MatrixOrder Kronecker BigOperators Matrix

-- Choi indices are grouped as (reference A, output A) and (reference B, output B).
abbrev BadhaniDasChoiDensity (Y : Type*) [Fintype Y] [DecidableEq Y] :=
  { σ : CStarMatrix Y Y ℂ //
    0 ≤ σ ∧ Matrix.trace (CStarMatrix.ofMatrix.symm σ) = 1 }

abbrev BadhaniDasQubitAlgebra := CStarMatrix (Fin 2) (Fin 2) ℂ

abbrev BadhaniDasQubitCPMap :=
  CompletelyPositiveMap BadhaniDasQubitAlgebra BadhaniDasQubitAlgebra

abbrev BadhaniDasQubitChannel :=
  { Q : BadhaniDasQubitCPMap // ∀ Z : BadhaniDasQubitAlgebra,
    Matrix.trace (CStarMatrix.ofMatrix.symm (Q Z)) =
      Matrix.trace (CStarMatrix.ofMatrix.symm Z) }

open scoped Classical in
noncomputable def badhaniDasDmax {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : EReal :=
  if ∃ t : ℝ, 0 ≤ t ∧ ρ ≤ t • σ then
    ((Real.logb 2 (sInf {t : ℝ | 0 ≤ t ∧ ρ ≤ t • σ}) : ℝ) : EReal)
  else ⊤

noncomputable def badhaniDasStateMinEntropy {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (ρ : Matrix (X × Y) (X × Y) ℂ) : EReal :=
  -⨅ σ : BadhaniDasChoiDensity Y,
    badhaniDasDmax ρ ((1 : Matrix X X ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm σ.val)

abbrev BadhaniDasAB (d : ℕ) := Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ

abbrev BadhaniDasChoiIndex (d : ℕ) := (Fin d × Fin d) × (Fin 2 × Fin 2)

noncomputable def badhaniDasChoi {d : ℕ} (N : BadhaniDasAB d → BadhaniDasAB d) :
    Matrix (BadhaniDasChoiIndex d) (BadhaniDasChoiIndex d) ℂ :=
  fun x y =>
    N (Matrix.single (x.1.1, x.2.1) (y.1.1, y.2.1) (1 : ℂ))
      (x.1.2, x.2.2) (y.1.2, y.2.2)

noncomputable def badhaniDasChoiState {d : ℕ} (N : BadhaniDasAB d → BadhaniDasAB d) :
    Matrix (BadhaniDasChoiIndex d) (BadhaniDasChoiIndex d) ℂ :=
  ((d * 2 : ℕ) : ℝ)⁻¹ • badhaniDasChoi N

noncomputable def badhaniDasQubitChoi (Q : BadhaniDasQubitCPMap) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun x y =>
    CStarMatrix.ofMatrix.symm
      (Q (CStarMatrix.ofMatrix (Matrix.single x.1 y.1 (1 : ℂ)))) x.2 y.2

noncomputable def badhaniDasChannelMinEntropy {d : ℕ}
    (N : BadhaniDasAB d → BadhaniDasAB d) : EReal :=
  -⨅ Q : BadhaniDasQubitChannel,
    badhaniDasDmax (badhaniDasChoi N)
      ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ badhaniDasQubitChoi Q.val)

noncomputable def badhaniDasNoisyUnitary {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d × Fin 2) ℂ) (p : ℝ) (Z : BadhaniDasAB d) :
    BadhaniDasAB d :=
  p • (Z.trace • (((d * 2 : ℕ) : ℂ)⁻¹ • (1 : BadhaniDasAB d))) +
    (1 - p) • ((U : BadhaniDasAB d) * Z * star (U : BadhaniDasAB d))

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (U : Matrix.unitaryGroup (Fin d × Fin 2) ℂ) (p : ℝ),
    0 ≤ p → p ≤ 1 →
      badhaniDasChannelMinEntropy (badhaniDasNoisyUnitary U p) =
        badhaniDasStateMinEntropy (badhaniDasChoiState (badhaniDasNoisyUnitary U p)) -
          ((Real.logb 2 d : ℝ) : EReal)
