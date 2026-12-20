import Q484.SingleCrystal.ChainNodeArchPrices
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.HeightFull
set_option maxHeartbeats 1000000
theorem ArchRowGrid.mono {B J R F : Type} [AddCommGroup B] [Field F] {N : ℕ}
    {τ : F →+* ℂ} {β : killedBy N B ≃+ ZMod N × ZMod N}
    {X : B → F} {D : J → B} {valid : R → Prop} {pt : R → B} {V : R → F} {Y : R → J → F}
    {C L H C' L' H' : ℝ} {pole : ℕ}
    (h : ArchRowGrid τ β X D valid pt V Y C L H pole)
    (hc : C ≤ C') (hl : L ≤ L') (hh : H ≤ H') :
    ArchRowGrid τ β X D valid pt V Y C' L' H' pole := by
  intro x e
  obtain ⟨bad,hb,good⟩ := h x e
  refine ⟨bad,hb,?_⟩
  intro a ha r hr he
  obtain ⟨v,y,nz,u,add⟩ := good a ha r hr he
  have hC := mul_le_mul_of_nonneg_right hc (sq_nonneg (N:ℝ))
  have hH := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) N)
  refine ⟨v.trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)),
    fun j => ⟨(y j).1.trans hH,(y j).2.trans hH⟩,nz,u.trans hC,?_⟩
  intro j
  obtain ⟨p,m,u₁,u₂⟩ := add j
  exact ⟨p,m,u₁.trans hC,u₂.trans hC⟩

theorem chainNodeArchUniform {J P : Type} [Finite J] [Finite P]
    (marked : J → ℝ → ℝ → ℝ → Prop) (pure : P → ℝ → ℝ → Prop)
    (h : ∀ j, ∃ C L H, 0 ≤ C ∧ 0 ≤ L ∧ 1 ≤ H ∧ marked j C L H)
    (g : ∀ i, ∃ C L, 0 ≤ C ∧ 0 ≤ L ∧ pure i C L) :
    ∃ A : ℝ, 1 ≤ A ∧
      (∀ j, ∃ C L H, C ≤ A ∧ L ≤ A ∧ H ≤ A ∧ marked j C L H) ∧
      (∀ i, ∃ C L, C ≤ A ∧ L ≤ A ∧ pure i C L) := by
  choose C L H _ _ _ hm using h
  choose c l _ _ hp using g
  let m := fun j => max (max (C j) (L j)) (H j)
  let p := fun i => max (c i) (l i)
  obtain ⟨A,ha⟩ := (Set.finite_range (Sum.elim m p)).bddAbove
  have ub (x : J ⊕ P) : Sum.elim m p x ≤ max 1 A :=
    (ha (Set.mem_range_self x)).trans (le_max_right _ _)
  refine ⟨max 1 A,le_max_left _ _,?_,?_⟩
  · intro j
    obtain ⟨hcl,hh⟩ := max_le_iff.mp (show m j ≤ max 1 A from ub (.inl j))
    exact ⟨C j,L j,H j,(max_le_iff.mp hcl).1,(max_le_iff.mp hcl).2,hh,hm j⟩
  · intro i
    obtain ⟨hc,hl⟩ := max_le_iff.mp (show p i ≤ max 1 A from ub (.inr i))
    exact ⟨c i,l i,hc,hl,hp i⟩
#print axioms ArchRowGrid.mono
#print axioms chainNodeArchUniform
end Q484.JointCrystal
