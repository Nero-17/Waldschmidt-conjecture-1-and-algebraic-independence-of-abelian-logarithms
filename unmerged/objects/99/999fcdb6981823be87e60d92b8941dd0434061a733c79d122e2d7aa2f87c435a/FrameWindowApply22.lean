import Q484.SingleCrystal.ChainSource
import Q484.CrystalFull.FrameWindow22

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Finset NumberField Q484.CrystalFull
open scoped Classical NumberField
set_option maxHeartbeats 1800000
variable {I J : Type} [Fintype I] [DecidableEq I] {d N : ℕ} [NeZero N]
    (idx : Fin d ≃ Col I J)

include idx in
theorem frameWindowApply22 {P V F ι : Type} [Fintype P] [Field F] [NumberField F]
    [Finite ι] (ω₁ ω₂ : ι → ℂ)
    (span : ∀ σ (z : ℂ), ∃ a b : ℝ, z = a * ω₁ σ + b * ω₂ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : (Fin d → ZMod N) → V → F) (A ε : ℝ), 0 ≤ ε →
    ∀ q : ℕ,
    Fintype.card (CurveBoxBlock I)*(Fintype.card P*⌊(2*C*ε*N+2)^2⌋₊)*q ≤ N^2 →
    (∀ w : InfinitePlace F,
      ∃ (shift : CurveBoxBlock I → ZMod N → ℂ) (pole : CurveBoxBlock I → P → ℂ)
        (σ : CurveBoxBlock I → ι) (perm : CurveBoxBlock I → ZMod N →
          ((Fin 2 → ZMod N) ≃ (ZMod N × ZMod N))),
      ∀ y i, Real.exp A < ‖w.embedding (x y i)‖ →
        ∃ b p, ∃ k l : ℤ, let a := y (idx.symm .scalar)
          let z := perm b a (curveBoxPair idx b y)
          dist (shift b a + ((z.1.val:ℝ)/N) • ω₁ (σ b) + ((z.2.val:ℝ)/N) • ω₂ (σ b))
            (pole b p + (k:ℝ) • ω₁ (σ b) + (l:ℝ) • ω₂ (σ b)) < ε) →
    ∃ arch : InfinitePlace F → (Fin d → ZMod N) → Prop,
      (∀ w y, (univ.filter fun a => ¬arch w (y + curveSampleEmbed idx a)).card * q ≤
        Fintype.card (CurveBoxBlock I → Fin 2 → ZMod N)) ∧
      ∀ w y, arch w y → ∀ i, ‖w.embedding (x y i)‖ ≤ Real.exp A := by
  obtain ⟨C,hC,disc⟩ := frameWindow22 ω₁ ω₂ span
  refine ⟨C,hC,?_⟩
  intro x A ε hε q hq cover
  refine ⟨fun w y => ∀ i, ‖w.embedding (x y i)‖ ≤ Real.exp A, ?_, fun _ _ h => h⟩
  intro w y
  obtain ⟨shift,pole,σ,perm,hcover⟩ := cover w
  choose t ht hm using fun b a p => disc (σ b) N ε hε (shift b a) (pole b p)
  let bad := fun b a => (univ.biUnion (t b a)).map (perm b a).symm.toEmbedding
  have hb : ∀ b a, (bad b a).card ≤ Fintype.card P*⌊(2*C*ε*N+2)^2⌋₊ := by
    intro b a
    unfold bad
    rw [card_map]
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum (fun p _ => Nat.le_floor (ht b a p))).trans (by simp)
  refine le_trans (Nat.mul_le_mul_right q (card_le_card ?_)) (curveTranslatedBad idx bad hb hq y)
  intro a ha
  refine mem_filter.mpr ⟨mem_univ _,fun hkeep => (mem_filter.mp ha).2 ?_⟩
  intro i
  apply le_of_not_gt
  intro hi
  obtain ⟨b,p,k,l,hp⟩ := hcover _ i hi
  apply hkeep b
  exact mem_map.mpr ⟨_,mem_biUnion.mpr ⟨p,mem_univ _,hm b _ p _ k l hp⟩,
    (perm b _).symm_apply_apply _⟩

#print axioms frameWindowApply22
end Q484.JointCrystal

