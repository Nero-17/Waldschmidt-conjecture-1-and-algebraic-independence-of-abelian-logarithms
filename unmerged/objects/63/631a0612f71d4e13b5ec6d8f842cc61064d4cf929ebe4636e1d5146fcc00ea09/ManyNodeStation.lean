import Q484.JointCrystal.ManyNodeResidue
namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Smooth Q484.Arch Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {I J : Type} {d N : ℕ} [NeZero N] (h : Fin d ≃ Col I J) (i : I)
    {Γ E : Type} [Group Γ] [AddCommGroup E] [DistribMulAction Γ E]
    (label : (Fin 2 → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : Γ, g • (N • Q) = N • Q) (g : Γ)
    (M : Matrix (Fin d) (Fin d) (ZMod N)) (hM : IsUnit M)

theorem manyNodePerm (x : Fin d → ZMod N)
    (hs : (M *ᵥ x) (h.symm .scalar) = x (h.symm .scalar))
    (hl : curveBoxPair h (.inl i) (M *ᵥ x) =
      torsionAction label hi ho g (curveBoxPair h (.inl i) x) -
        (x (h.symm .scalar)).val • shiftLabel label ho Q hf g)
    (hm : ∀ j, curveBoxPair h (.inr (.inl j)) (M *ᵥ x) =
      torsionAction label hi ho g (curveBoxPair h (.inr (.inl j)) x)) :
    fullGridPerm label hi ho Q hf g (curveMarkedSource h i x) =
      curveMarkedSource h i (curveBoxTransport M hM x) := by
  simp only [curveBoxTransport_apply,fullGridPerm_apply,gridPerm_apply,
    curveMarkedSource,hs,hl,hm,map_neg,neg_sub]
  rw [sub_eq_add_neg,add_comm]

local notation "G" => Multiplicative (Fin d → ZMod N)

theorem manyNodeStation {K : Type} [Field K]
    (κ : (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : K) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ : G → G →* Kˣ)
    (hχ : ∀ x y : G, (χ x y : K) = ζ ^ (∑ j, x.toAdd j * y.toAdd j).val)
    (a : ℤ) (m : Option (Fin 2) → Fin 2 → ℤ) (w : Fin d → ℂ)
    (hp : ∀ x, fullGridPerm label hi ho Q hf g (curveMarkedSource h i x) =
      curveMarkedSource h i (curveBoxTransport M hM x))
    (L : ℕ) :
    let b := stationJetCoeff (fun x : FullGrid (Fin 2) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a m x).val / N))
      (fun _ => w)
    shiftedJet (jetIndices d L) (manyNodeJetOrder L (Multiplicative.toAdd : G ≃ _)
      Multiplicative.toAdd.bijective) 1
      (fun x => b (fullGridPerm label hi ho Q hf g (curveMarkedSource h i x))) =
    globalShiftLetter L (fun y => τ (globalShiftChar χ (curveBoxDual M hM κ)
      (curveBoxDual_bijective M hM κ) (fun j => (manyNodeFrequency h i a m j : ZMod N)) y : K)) w := by
  intro b
  apply manyNodeShiftLetter
  intro y
  funext k
  simp only [b,stationJetCoeff,hp]
  rw [manyNodeResiduePhase h i a m M hM κ τ ζ hζ χ hχ y]

#print axioms manyNodeStation
end
end Q484.JointCrystal
