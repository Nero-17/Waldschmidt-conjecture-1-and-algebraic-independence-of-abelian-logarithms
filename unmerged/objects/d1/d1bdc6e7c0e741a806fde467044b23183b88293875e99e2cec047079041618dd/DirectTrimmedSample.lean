import Q484.SignedFull.DirectTrimmedLifted
import Q484.SignedFull.DirectRightSample
import Q484.SignedFull.DirectPricedSampleRegister
import Q484.SignedFull.SampleIntegral
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
open Q484.Height Q484.Crystal Q484.Readout Q484.CompareFull Q484.Division
open Q484.Local Q484.Mixed NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option Elab.async false

theorem trimmed_sample_of_pair {F Base S I₀ J₀ Y W : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    [Fintype Y] [DecidableEq Y] [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    (row col : J₀ → I₀)
    (r : ℕ) (marks : MarkIndex I₀ J₀ → ℤ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (K : W → Type) [∀ v, NormedField (K v)] [∀ v, IsUltrametricDist (K v)] (σ : ∀ v, F →+* K v)
    (x : ∀ v, MarkParam I₀ J₀ → K v)
    (op : W → S → Matrix Y Y (MvPolynomial (MarkParam I₀ J₀) F)) (raw : S → Matrix Y Y F)
    (U : Matrix Y Y F) (corr : W → Matrix Y Y F) (lift : W → S → Matrix Y Y F)
    (deleted q e : ℕ) (M P : ℝ)
    (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hden : ∀ v u i j, ∃ t : 𝓞 F, ((q^(2*e):ℕ):F) * lift v u i j = algebraMap (𝓞 F) F t)
    (hrank : ∀ v u, (lift v u).rank ≤ deleted + (1 - U).rank + (1 - corr v).rank)
    (pair : ∀ v u i j,
      let repl := op v u * (corr v).map (C : F →+* MvPolynomial (MarkParam I₀ J₀) F) + (lift v u).map C
      localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
        (eval (x v) (MvPolynomial.map (σ v) ((repl i j))))) :
    TrimmedSample (Base := Base) row col r marks H₀ N radius digits
      K σ x op raw U corr lift deleted q e M P := by
  unfold TrimmedSample
  intro site letters adj emb point actual rc rl Dp₀ δp τ g U₀ n hn Ω hτ L i y siteLetters ρ cost b₀ steps fit priced
    scalar out input w c u hwu p Bp Rp hBp hwp hcp hlp hBD hα ho hi
    base matrix raw' pairs b coef node op' poly P' rawOp ops shift Mp
  refine ⟨?_,?_,?_⟩
  · intro dop dw dc dout din dα hdop hdw hdc hdo hdi hda den l k
    have clear := sample_integral row col 1 (fun _ => none) letters adj (lift site) digits u w c (waveIndices radius)
      word (directionEndpoint r out) input scalar hdop (hden site) hdw hdc hdo hdi hda hlp
      (n := length*s) (fun t => (word_length t).le) l k
    exact ⟨clear.1, clear.1⟩
  · intro l k
    rw [max_self]
    exact right_sample_site r emb
      (fun _ _ => IsUltrametricDist.norm_add_le_max _ _) point matrix actual digits u w c
      (waveIndices radius) hBp (show 0 ≤ δp by unfold δp; positivity) hwp hcp
      (Real.one_le_rpow (by norm_num) hM) hlp (pair site) word out input scalar hBD hα
      (n := length*s) (fun t => (word_length t).le) ho hi l k
  · exact cm_priced_sample_register row col r marks U₀ n hn Ω hτ i y priced letters adj (lift site)
      rc rl le_rfl (hrank site) (fun _ => rfl) scalar out input w c u hwu

#print axioms trimmed_sample_of_pair
end Q484.Signed.Direct
