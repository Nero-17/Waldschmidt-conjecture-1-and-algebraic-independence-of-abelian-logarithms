import Q484.SingleCrystal.ChainNodeArchMarked
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection Q484.Crystal Finset
open NumberField WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem chainNodeArchRatio {I K : Type} [Fintype I] [Field K] [NumberField K]
    {J : I → Type} [∀ i, Fintype (J i)]
    (g₂ g₃ : K) (u t : ∀ i, J i → K)
    (C L H : ℝ) (hc : 0 ≤ C) (hl : 0 ≤ L) (hh : 1 ≤ H) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {F B R : Type} [Field F] [NumberField F] [Algebra K F] [AddCommGroup B]
    {N : ℕ} [NeZero N] (τ : F →+* ℂ) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (φ : B →+ Point ((markedShort g₂ g₃).baseChange F)) (_ : Function.Injective φ)
    (mark : ∀ i, J i → B) (valid : R → Prop) (pt : R → I → B) (V : R → I → F)
    (tor : R → ∀ i, J i → F) (m : R → ZMod N),
    (∀ i j, (2:ℕ) • φ (mark i j) ≠ 0) →
    (∀ i j, markedX (φ (mark i j)) = algebraMap K F (u i j)) →
    (∀ i j, markedY (φ (mark i j)) = algebraMap K F (t i j)) →
    ∀ r, valid r →
    let a := fun r => gridPhysical (J:=J) (L:=F) (markedShort g₂ g₃) (m r).val N
      (fun i => φ (pt r i)) (fun i j => φ (mark i j)) (V r) (tor r)
    (∀ i, ArchRowPrice τ β (fun y => markedX (φ y)) (mark i) valid
      (fun r => pt r i) (fun r => V r i) (fun r => (a r).Y i) C L H (pt r i)) →
    ∀ ok j, ‖τ (ratio (point ok (a r)) j)‖ ≤ Real.exp (A*(1+Real.log N)) := by
  obtain ⟨D,hD,ratio⟩ := curveSampleArchRatio g₂ g₃ u t
  obtain ⟨A,hA,scale⟩ := curveSampleArchScale C L H D hc hl hh hD
  refine ⟨A,hA,?_⟩
  intro F B R _ _ _ _ N _ τ β φ inj mark valid pt V tor m hn hu ht r hr a price ok
  obtain ⟨R₀,hR,hA',hx,hv,hy⟩ := scale N (NeZero.pos N)
  have h := fun i => price i r hr rfl
  have nz : ∀ x, x ≠ 0 → φ x ≠ 0 := fun x ne => by rw [← map_zero φ]; exact inj.ne ne
  apply ratio F τ (m r) (fun i => φ (pt r i)) (fun i j => φ (mark i j)) (V r) (tor r)
    ok R₀ _ hR hA' hn hu ht
  · intro i
    refine ⟨nz _ (h i).2.2.1, (h i).2.2.2.1.trans hx, ?_⟩
    intro j
    rw [← map_add,← map_sub]
    obtain ⟨hp,hm,xp,xm⟩ := (h i).2.2.2.2 j
    exact ⟨nz _ hp,nz _ hm,xp.trans hx,xm.trans hx⟩
  · exact fun i => (h i).1.trans hv
  · exact fun i j => ⟨((h i).2.1 j).1.trans hy, ((h i).2.1 j).2.trans hy⟩
#print axioms chainNodeArchRatio
end Q484.JointCrystal
