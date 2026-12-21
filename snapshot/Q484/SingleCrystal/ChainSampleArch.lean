import Q484.SingleCrystal.ChainSource
import Q484.HeightComplex.BadLattice

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Finset NumberField
open scoped Classical NumberField
set_option maxHeartbeats 1800000
variable {I J : Type} [Fintype I] [DecidableEq I] {d N : ℕ} [NeZero N]
    (idx : Fin d ≃ Col I J)

theorem curveSampleArch {P V F : Type} [Fintype P] [Field F] [NumberField F]
    (x : (Fin d → ZMod N) → V → F) (A : ℝ) (q : ℕ)
    (hq : Fintype.card (CurveBoxBlock I)*Fintype.card P*q ≤ N^2)
    (cover : ∀ w : InfinitePlace F,
      ∃ (shift : CurveBoxBlock I → ZMod N → ℂ) (pole : CurveBoxBlock I → P → ℂ)
        (ω₁ ω₂ : CurveBoxBlock I → ℂ) (u v : CurveBoxBlock I → ℂ →L[ℝ] ℝ)
        (C ε : ℝ) (perm : CurveBoxBlock I → ZMod N →
          ((Fin 2 → ZMod N) ≃ (ZMod N × ZMod N))),
      (∀ b, u b (ω₁ b) = 1 ∧ u b (ω₂ b) = 0 ∧ v b (ω₁ b) = 0 ∧ v b (ω₂ b) = 1 ∧
        ‖u b‖ ≤ C ∧ ‖v b‖ ≤ C) ∧ 16*C*ε*N ≤ 1 ∧
      ∀ y i, Real.exp A < ‖w.embedding (x y i)‖ →
        ∃ b p, ∃ k l : ℤ, let a := y (idx.symm .scalar)
          let z := perm b a (curveBoxPair idx b y)
          dist (shift b a + ((z.1.val:ℝ)/N) • ω₁ b + ((z.2.val:ℝ)/N) • ω₂ b)
            (pole b p + (k:ℝ) • ω₁ b + (l:ℝ) • ω₂ b) < 8*ε) :
    ∃ arch : InfinitePlace F → (Fin d → ZMod N) → Prop,
      (∀ w y, (univ.filter fun a => ¬arch w (y + curveSampleEmbed idx a)).card * q ≤
        Fintype.card (CurveBoxBlock I → Fin 2 → ZMod N)) ∧
      ∀ w y, arch w y → ∀ i, ‖w.embedding (x y i)‖ ≤ Real.exp A := by
  refine ⟨fun w y => ∀ i, ‖w.embedding (x y i)‖ ≤ Real.exp A, ?_, fun _ _ h => h⟩
  intro w y
  obtain ⟨shift,pole,ω₁,ω₂,u,v,C,ε,perm,h,hs,hcover⟩ := cover w
  choose t ht hm using fun b a p => bad_lattice_disc (N:=N) (shift b a) (pole b p)
    (ω₁ b) (ω₂ b) (u b) (v b) (h b).1 (h b).2.1 (h b).2.2.1 (h b).2.2.2.1
    (h b).2.2.2.2.1 (h b).2.2.2.2.2 hs
  let bad := fun b a => (univ.biUnion (t b a)).map (perm b a).symm.toEmbedding
  have hb : ∀ b a, (bad b a).card ≤ Fintype.card P := by
    intro b a
    unfold bad
    rw [card_map]
    exact card_biUnion_le.trans ((sum_le_sum (fun p _ => ht b a p)).trans (by simp))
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

#print axioms curveSampleArch
end Q484.JointCrystal
