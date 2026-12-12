-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.Information.BadhaniDasNoisyUnitary

open D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState QuantumChannel)
open D5.S3.Quantum.Information.BadhaniDasNoisyUnitary
  (Dmax condMinEntropy choiN choiState channelCondMinEntropy noisyUnitary claim result)
open scoped Kronecker Matrix

private theorem badhaniDas_iInf_density {Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : CStarMatrix Y Y ℂ → EReal) :
    (⨅ σ : BadhaniDasChoiDensity Y, f σ.val) = ⨅ σ : DensityState Y, f σ.val := by
  apply le_antisymm
  · apply le_iInf
    rintro ⟨σ, hpos, htrace⟩
    exact iInf_le (fun ρ : BadhaniDasChoiDensity Y => f ρ.val) ⟨σ, hpos, htrace⟩
  · apply le_iInf
    rintro ⟨σ, hpos, htrace⟩
    exact iInf_le (fun ρ : DensityState Y => f ρ.val) ⟨σ, hpos, htrace⟩

private theorem badhaniDas_iInf_channel (f : BadhaniDasQubitCPMap → EReal) :
    (⨅ Q : BadhaniDasQubitChannel, f Q.val) =
      ⨅ Q : QuantumChannel (Fin 2) (Fin 2), f Q.toCompletelyPositiveMap := by
  apply le_antisymm
  · apply le_iInf
    intro Q
    exact iInf_le (fun P : BadhaniDasQubitChannel => f P.val)
      ⟨Q.toCompletelyPositiveMap, fun Z => Q.trace_preserving Z⟩
  · apply le_iInf
    intro Q
    exact iInf_le (fun P : QuantumChannel (Fin 2) (Fin 2) => f P.toCompletelyPositiveMap)
      ⟨Q.val, Q.property⟩

private theorem badhaniDas_channel_entropy_eq {d : ℕ}
    (N : BadhaniDasAB d → BadhaniDasAB d) :
    badhaniDasChannelMinEntropy N = channelCondMinEntropy N := by
  unfold badhaniDasChannelMinEntropy channelCondMinEntropy
  simpa only [badhaniDasDmax, Dmax, badhaniDasChoi, choiN, badhaniDasQubitChoi] using
    congrArg (fun h : EReal => -h)
      (badhaniDas_iInf_channel (fun Q =>
        badhaniDasDmax (badhaniDasChoi N)
          ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ badhaniDasQubitChoi Q)))

private theorem badhaniDas_state_entropy_eq {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (ρ : Matrix (X × Y) (X × Y) ℂ) :
    badhaniDasStateMinEntropy ρ = condMinEntropy ρ := by
  unfold badhaniDasStateMinEntropy condMinEntropy
  simpa only [badhaniDasDmax, Dmax] using
    congrArg (fun h : EReal => -h)
      (badhaniDas_iInf_density (fun σ =>
        badhaniDasDmax ρ ((1 : Matrix X X ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm σ)))

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro d hd U p hp hp'
  rw [badhaniDas_channel_entropy_eq, badhaniDas_state_entropy_eq]
  have h := result
  unfold claim at h
  simpa only [badhaniDasNoisyUnitary, noisyUnitary, badhaniDasChoiState, choiState,
    badhaniDasChoi, choiN] using h d hd U p hp hp'
