import Q484.SignedFull.DirectManyProductRestriction
import Q484.JointCrystal.ManyNodeFinalJet
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Readout Q484.Upper Matrix
open scoped Classical
open Q484.Signed.Direct Q484.CrystalFull Q484.Mixed MvPolynomial
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {I Γ : Type} [Group Γ] [LinearOrder I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  {N d : ℕ} [NeZero N]
  {Y A D : Type} [AddCommGroup Y] [AddCommGroup A] [AddCommGroup D]
  [DistribMulAction Γ Y] [DistribMulAction Γ A] [DistribMulAction Γ D]
  (h : Fin d ≃ Col I (PairIndex I))
  (P Q : Y) (hQ : N • Q = P) (fixed : ∀ g : Γ, g • P = P)
  (b : killedBy N Y ≃+ TorsionCoords I N)
  (β₀ : killedBy N D ≃+ ZMod N × ZMod N) (β : killedBy N A ≃+ ZMod N × ZMod N)
  (π : I → Y →+ A)
  (proj : ∀ (z : killedBy N Y) (i : I), π i z.val = (β.symm ((b z).1 i)).val)
  (equiv : ∀ i (g : Γ) y, π i (g • y) = g • π i y)

open Q484.Smooth Q484.Arch
local notation "G" => Multiplicative (Fin d → ZMod N)

include proj equiv in
theorem manyProductError {K : Type} [Field K]
    (i : I) (g : Γ) (κ : (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : K)
    (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ : G → G →* Kˣ)
    (hχ : ∀ x y : G, (χ x y : K) = ζ ^ (∑ j, x.toAdd j * y.toAdd j).val)
    {R : Type} (curve : I → R) (u : R) (n : ℕ)
    (row col : PairIndex I → I) (ch qq : I → MvPolynomial (FinalParam I (PairIndex I) R) K)
    (marks : MarkIndex I (PairIndex I) → ℂ) (B : R → Matrix (Fin 2) (Fin 2) ℂ)
    (f : FullGrid (Fin 2) N → (Fin d → ℕ) → K)
    (a : ℤ) (m : Option (Fin 2) → Fin 2 → ℤ)
    (L : ℕ) {bad q : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : bad*q ≤ Fintype.card (FullGrid (Fin 2) N)) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let perm := fullGridPerm (manyNodeLabel β) (manyNodeLabelInj β) (manyNodeLabelOnto β)
      (π i Q) (fun s => manyNodePointFixed P Q hQ fixed π i s (equiv i s)) g

    let freq := manyNodeFrequency h i a m
    let D₀ := manyNodeDirection h curve u n row col ch qq marks B τ
    let w := fun j => ∑ k, transportedJet B curve n (fun t b => marks (.inl (t,b)))
      (fun t => marks (.inr t)) row col (eval₂Hom τ (manyEntries marks B) ∘ ch)
      (eval₂Hom τ (manyEntries marks B) ∘ qq) (Pi.single (h k) 1) u (h j) * (freq k : ℂ)
    let c := stationJetCoeff (fun x : FullGrid (Fin 2) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a m x).val / N))
      (fun _ => w)
    let S := jetIndices d L
    let e := globalJetOrder (FullGrid (Fin 2) N) d L
    let U := (productJet L f).submatrix e.symm e.symm
    let V := productJet L (fun y : G => f (curveMarkedSource h i y.toAdd))
    (∃ H E, U.map τ = shiftedJet S (Equiv.refl _) 1 (fun x => c (perm x)) + H + E ∧
      H.rank ≤ bad*S.card ∧ ∀ y x, ‖E y x‖ ≤ ε) →
    let rows := Fintype.card (Fin d → ZMod N) / Fintype.card (FullGrid (Fin 2) N) * bad
    rows * q ≤ Fintype.card (Fin d → ZMod N) ∧
    ∃ H E, V.map τ = globalShiftLetter L (fun y => τ (globalShiftChar χ
      (curveBoxDual M.val M.isUnit κ) (curveBoxDual_bijective M.val M.isUnit κ)
      (fun j => (manyNodeFrequency h i a m j : ZMod N)) y : K)) (D₀ *ᵥ (fun k => (freq k : ℂ))) + H + E ∧
      H.rank ≤ rows * S.card ∧ ∀ y x, ‖E y x‖ ≤ ε := by
  intro ρ M perm freq D₀ w c S e U V decomp rows
  obtain ⟨jet,block,uJet⟩ := manyProduct_restriction h i L
    (Multiplicative.toAdd : G ≃ _) Multiplicative.toAdd.bijective f
  have eq : w = D₀ *ᵥ (fun k => (freq k : ℂ)) := by
    rw [← (manyNodeAllFrequency M.val M.isUnit D₀ freq κ τ ζ hζ χ hχ).2,
      Finset.sum_map_toList]
    funext j
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => (manyNodeFinalJet h curve u n row col ch qq marks B τ freq k j).symm
  have hh := manyNodeActualError h P Q hQ fixed b β₀ β π proj equiv i g κ τ ζ hζ χ hχ
    a m w L hε hbad U V jet block decomp uJet
  rw [← eq]
  exact hh

#print axioms manyProductError
end
end Q484.JointCrystal


