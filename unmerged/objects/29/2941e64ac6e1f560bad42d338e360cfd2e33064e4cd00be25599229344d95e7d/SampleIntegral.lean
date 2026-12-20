import Q484.SignedFull.ClearSliceTerms
import Q484.SignedFull.MarkedFamilyShift
import Q484.SignedFull.RightSampleSite
namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial NumberField
open Q484.Smooth Q484.Spectral Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {I J V X F W Y : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    {m s : ℕ} {Ξ : Type}

theorem sample_integral (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))
    (op : Ξ → Matrix X X (MvPolynomial V F)) (corr : Matrix X X F) (lift : Ξ → Matrix X X F)
    (digits : Fin (m*s) × Bool → ℤ → List Ξ) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F) (S : Finset ℕ)
    (words : W → List (Fin (m*s) × Bool)) (out : Matrix Y X F) (input : Matrix X Y F) (α : F)
    {a b dw dc dout din dα p n : ℕ}
    (hop : ∀ z i j, clearsGrid a ((op z * corr.map (C : F →+* MvPolynomial V F)) i j))
    (hlift : ∀ z i j, ∃ t : 𝓞 F, (b : F) * lift z i j = algebraMap (𝓞 F) F t)
    (hw : ∀ t j, j ∈ S → ∃ z : 𝓞 F, (dw : F) * w t j = algebraMap (𝓞 F) F z)
    (hc : ∀ t i j, ∃ z : 𝓞 F, (dc : F) * c t i j = algebraMap (𝓞 F) F z)
    (ho : ∀ i j, ∃ z : 𝓞 F, (dout : F) * out i j = algebraMap (𝓞 F) F z)
    (hi : ∀ i j, ∃ z : 𝓞 F, (din : F) * input i j = algebraMap (𝓞 F) F z)
    (hα : ∃ z : 𝓞 F, (dα : F) * α = algebraMap (𝓞 F) F z)
    (hp : ∀ t z, (digits t z).length ≤ p) (hn : ∀ t, (words t).length ≤ n) (l : W × Y) (k : Y) :
    let raw : Ξ → Matrix X X (MvPolynomial V F) := fun z => op z * corr.map (C : F →+* MvPolynomial V F) + (lift z).map C
    let base := entryBasis (Ξ := Ξ) (X := X) (F := F)
    let coeff := fun z (j : X × X) => raw z j.1 j.2
    let rawOp := sampledOps (weightedLetters base coeff Finset.univ) digits u
    let poly := fun t => (∑ j ∈ S, (C (w t j) : MvPolynomial V F) • rawOp t j) + (c t).map C
    let shift := C α * sliceMatrix poly words (out.map C) (input.map C) l k
    let den := sliceDenom dα dout (Nat.lcm (dw * (Nat.lcm a b)^p) dc) din n
    clearsGrid den shift ∧ clearsGrid den (chartSubstitution row col scale idx shift) := by
  intro raw base coeff rawOp poly shift den
  have hraw : ∀ z i j, clearsGrid (Nat.lcm a b) (raw z i j) := by
    intro z i j
    exact clearsGrid.add_same ((hop z i j).dvd (Nat.dvd_lcm_left _ _))
      ((clearsGrid.of_scalar (hlift z i j)).dvd (Nat.dvd_lcm_right _ _))
  have he : weightedLetters base coeff Finset.univ = raw := weighted_entries raw
  have hprod : ∀ t j, j ∈ S → ∀ i k, clearsGrid ((Nat.lcm a b)^p) (rawOp t j i k) := by
    intro t j _ i k
    unfold rawOp
    rw [he]
    exact (clearsGrid.word hraw (digits t (u t j)) i k).dvd (pow_dvd_pow _ (hp t _))
  have hshift : clearsGrid den shift := clearsGrid.slice
    (clearsGrid.weighted_ops hprod hw hc (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))
    ho hi hα hn l k
  refine ⟨hshift,?_⟩
  simpa only [rename_id,AlgHom.id_apply] using cm_chart_clear_substitution row col scale idx shift hshift

#print axioms sample_integral
end Q484.HeightGrid
