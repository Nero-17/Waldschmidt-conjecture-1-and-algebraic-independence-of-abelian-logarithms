import Q484.JointCrystal.ManyPairArchBound
import Q484.JointCrystal.ManyPairVectorFamily
import Q484.SingleCrystal.ChainNodeArchGridsEmbed
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open NumberField WeierstrassCurve.Affine Finset
open Q484.Geometry Q484.AddSection Q484.AddGraph
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra weierstrassAction
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem manyPairArchPure {K : Type} [Field K] [NumberField K]
    (D : ArchGridsSource) (M : ManyNodeVectorModel K) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
    ∀ {F : Type} [Field F] [NumberField F] [Algebra K F] {N : ℕ} [NeZero N]
    {τ : F →+* ℂ} {X : M.A.pointsOver F → F}
    (_ : D.Embed M τ X) (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (p : killedBy N (M.A.pointsOver F)), p.val ≠ 0 →
    ‖τ (X p.val)‖ ≤ C*N^2 ∧ ‖τ (M.value (M.pure β p.val))‖ ≤ L*N := by
  obtain ⟨C,L,hc,hl,run⟩ := D.pure M
  refine ⟨C,L,hc,hl,?_⟩
  intro F _ _ _ N _ τ X emb β p hp
  let e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N := Fintype.equivOfCardEq
    (by simp [Fintype.card_fun,pow_two])
  obtain ⟨bad,hbad,good⟩ := run emb β (fun _ => True)
    (fun r : killedBy N (M.A.pointsOver F) => r.val) (fun r _ => r.property) 0 e
  have h (x : killedBy N (M.A.pointsOver F)) (hx : e.symm (β x) ∉ bad) := by
    have price := good _ hx
    rw [zero_add,Equiv.apply_symm_apply,AddEquiv.symm_apply_apply] at price
    exact price x trivial rfl
  have hz : e.symm (β 0) ∈ bad := by
    by_contra hn
    exact (h 0 hn).2.2.1 rfl
  have safe : e.symm (β p) ∉ bad := fun hin =>
    hp (congrArg Subtype.val (β.injective (e.symm.injective (card_le_one.mp hbad _ hin _ hz))))
  exact ⟨(h p safe).2.2.2.1,(h p safe).1⟩

theorem manyPairArchGrid {S K : Type} [Fintype S] [Field K] [NumberField K]
    (M : Option S → ManyNodeVectorModel K) (g₂ g₃ : Option S → K)
    (D : Option S → (K →ₐ[ℚ] ℂ) → ArchGridsSource) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {G F : Type} [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    {N : ℕ} [NeZero N],
    let W := fun i => markedShort (g₂ i) (g₃ i)
    ∀ (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
    (φ : ∀ i, (M i).A.pointsOver F →+ Point ((W i).baseChange F))
    (q : ∀ i, killedBy N ((W i).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
    (_ : ∀ i p, φ i (q i p).val = p.val)
    (P : G → ManyNodePoints W F N),
    (emb : ∀ (w : InfinitePlace F) i, (D i (w.embedding.comp (algebraMap K F)).toRatAlgHom).Embed
      (M i) w.embedding (fun y => markedX (φ i y))),
    ∀ (w : InfinitePlace F) y i, ‖w.embedding (ratio (point (manyPairValid P y)
      (manyPairValues P (manyPairVectorFamily M W β q P) y)) i)‖ ≤ Real.exp (A*(1+Real.log N)) := by
  choose C L _ _ run using fun a : Option S × (K →ₐ[ℚ] ℂ) => manyPairArchPure (D a.1 a.2) (M a.1)
  obtain ⟨H,hH⟩ := (Set.finite_range (fun a => max (C a) (L a))).bddAbove
  have pos : 0 ≤ max 0 H := le_max_left _ _
  obtain ⟨A,ha,bound⟩ := manyPairArchBound g₂ g₃ _ _ pos pos
  refine ⟨A,ha,?_⟩
  intro G F _ _ _ _ N _ W β φ q hq P emb w y
  by_cases hy : manyPairValid P y
  · let σ := (w.embedding.comp (algebraMap K F)).toRatAlgHom
    have get (i : Option S) (j : Fin 2) := by
      have ne : (q i (P y i j)).val ≠ 0 := fun eq => hy i j (by rw [← hq,eq,map_zero])
      have res := run (i,σ) (emb w i) (β i) (q i (P y i j)) ne
      have upper : max (C (i,σ)) (L (i,σ)) ≤ max 0 H :=
        (hH (Set.mem_range_self (i,σ))).trans (le_max_right _ _)
      obtain ⟨hc,hl⟩ := max_le_iff.mp upper
      exact And.intro (res.1.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
        (res.2.trans (mul_le_mul_of_nonneg_right hl (by positivity)))
    apply bound P (manyPairVectorFamily M W β q P) w y
    · intro i j
      rw [← hq i (P y i j)]
      exact (get i j).1
    · exact fun a => (get a.1 a.2).2
  · have hlog := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast NeZero.pos N)
    apply markedArchPoint w.embedding (by positivity)
    exact fun h => (hy h).elim

#print axioms manyPairArchPure
#print axioms manyPairArchGrid
end Q484.JointCrystal
