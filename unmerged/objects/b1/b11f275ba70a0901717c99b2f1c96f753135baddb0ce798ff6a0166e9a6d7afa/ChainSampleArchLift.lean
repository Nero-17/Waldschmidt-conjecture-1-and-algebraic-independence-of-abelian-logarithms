import Q484.SingleCrystal.ChainSampleArch
import Q484.HeightComplex.BadLattice

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Finset NumberField
open scoped Classical NumberField
set_option maxHeartbeats 1800000
variable {I J : Type} [Fintype I] [DecidableEq I] {d N : ℕ} [NeZero N]
    (idx : Fin d ≃ Col I J)

theorem curveSampleArchLift {T : CurveBoxBlock I → Type} [∀ b, AddCommGroup (T b)] {P V F : Type} [Fintype P] [Field F] [NumberField F]
    (x : (Fin d → ZMod N) → V → F) (A : ℝ) (q : ℕ)
    (hq : Fintype.card (CurveBoxBlock I)*Fintype.card P*q ≤ N^2)
    (cover : ∀ w : InfinitePlace F,
      ∃ (shift : CurveBoxBlock I → ZMod N → ℂ) (pole : CurveBoxBlock I → P → ℂ)
        (ω₁ ω₂ : CurveBoxBlock I → ℂ) (u v : CurveBoxBlock I → ℂ →L[ℝ] ℝ)
        (C ε : ℝ) (perm : CurveBoxBlock I → ZMod N →
          ((Fin 2 → ZMod N) ≃ (ZMod N × ZMod N))),
      (∀ b, u b (ω₁ b) = 1 ∧ u b (ω₂ b) = 0 ∧ v b (ω₁ b) = 0 ∧ v b (ω₂ b) = 1 ∧
        ‖u b‖ ≤ C ∧ ‖v b‖ ≤ C) ∧ 16*C*ε*N ≤ 1 ∧
      ∃ (π : ∀ b, ℂ →+ T b) (pts : (Fin d → ZMod N) → ∀ b, T b),
      (∀ b z, π b z = 0 → ∃ k l : ℤ, z = (k:ℝ) • ω₁ b + (l:ℝ) • ω₂ b) ∧
      (∀ y b, let a := y (idx.symm .scalar)
              let z := perm b a (curveBoxPair idx b y)
              π b (shift b a + ((z.1.val:ℝ)/N) • ω₁ b + ((z.2.val:ℝ)/N) • ω₂ b) = pts y b) ∧
      ∀ y, (∀ b z, π b z = pts y b → ∀ p, 8*ε ≤ dist z (pole b p)) →
        ∀ i, ‖w.embedding (x y i)‖ ≤ Real.exp A) :
    ∃ arch : InfinitePlace F → (Fin d → ZMod N) → Prop,
      (∀ w y, (univ.filter fun a => ¬arch w (y + curveSampleEmbed idx a)).card * q ≤
        Fintype.card (CurveBoxBlock I → Fin 2 → ZMod N)) ∧
      ∀ w y, arch w y → ∀ i, ‖w.embedding (x y i)‖ ≤ Real.exp A := by
  apply curveSampleArch (P:=P) idx x A q hq
  intro w
  obtain ⟨shift,pole,ω₁,ω₂,u,v,C,ε,perm,h,hs,π,pts,ker,rep,bound⟩ := cover w
  refine ⟨shift,pole,ω₁,ω₂,u,v,C,ε,perm,h,hs,?_⟩
  intro y i hi
  by_contra hno
  refine (not_lt_of_ge (bound y ?_ i)) hi
  intro b z hz p
  let a := y (idx.symm .scalar)
  let t := perm b a (curveBoxPair idx b y)
  let r := shift b a + ((t.1.val:ℝ)/N) • ω₁ b + ((t.2.val:ℝ)/N) • ω₂ b
  have hr : π b r = pts y b := rep y b
  obtain ⟨k,l,hl⟩ := ker b (r-z) (by rw [map_sub,hr,hz,sub_self])
  apply le_of_not_gt
  intro hp
  refine hno ⟨b,p,k,l,?_⟩
  change dist r _ < _
  rw [add_assoc,← hl,dist_eq_norm]
  rw [dist_eq_norm] at hp
  convert hp using 2
  abel

#print axioms curveSampleArchLift
end Q484.JointCrystal
