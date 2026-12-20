import Q484.HeightFull.MarkedArchRatioCombine
import Q484.HeightFull.Rank61SingleArchMerge

namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.Height.MarkedProjection Q484.JointCrystal
open NumberField Q484.Local Q484.AddChange WeierstrassCurve.Affine Real
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem actualArchJoinPhysical {K D : Type} [Field K] [NumberField K]
    [Fintype D] {J : D → Type} [∀ i, Fintype (J i)]
    (g₂ g₃ : K) (u t : ∀ i, J i → K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      {N : ℕ} [NeZero N] (w : InfinitePlace F) (r : ZMod N)
      {A : Type} [AddCommGroup A]
      (φ : A →+ Point ((markedShort g₂ g₃).baseChange F)) (_ : Function.Injective φ)
      (Q : D → A) (P : ∀ i, J i → A) (B : D → F) (c : ∀ i, J i → F)
      (ok : Prop) (R H : ℝ), 0 ≤ R → 4*(C+R) ≤ H →
      (∀ i j, (2:ℕ) • φ (P i j) ≠ 0) →
      (∀ i j, markedX (φ (P i j)) = algebraMap K F (u i j)) →
      (∀ i j, markedY (φ (P i j)) = algebraMap K F (t i j)) →
      (ok → Good Q P) →
      (ok → ∀ i, ‖w.embedding (markedX (φ (Q i)))‖ ≤ exp R) →
      (ok → ∀ i j, ‖w.embedding (markedX (φ (Q i + P i j)))‖ ≤ exp R) →
      (ok → ∀ i j, ‖w.embedding (markedX (φ (Q i - P i j)))‖ ≤ exp R) →
      (ok → ∀ i, ‖w.embedding (B i)‖ ≤ exp H) →
      (ok → ∀ i j, let y := gridParameter (markedShort g₂ g₃) (φ (P i j)) * c i j
        ‖w.embedding y‖ ≤ exp H ∧ ‖w.embedding (y⁻¹)‖ ≤ exp H) →
      ∀ i, ‖w.embedding (ratio (point ok (gridPhysical (markedShort g₂ g₃) r.val N
        (fun i => φ (Q i)) (fun i j => φ (P i j)) B c)) i)‖ ≤ exp H := by
  obtain ⟨C,hC,bound⟩ := markedArchCurvePhysical g₂ g₃ u t
  refine ⟨C,hC,?_⟩
  intro F _ _ _ N _ w r A _ φ inj Q P B c ok R H hR hH hn hu ht good hx hp hm hv hy
  have hpos : 0 ≤ H := le_trans (by positivity : 0 ≤ 4*(C+R)) hH
  let a := gridPhysical (markedShort g₂ g₃) r.val N (fun i => φ (Q i)) (fun i j => φ (P i j)) B c
  refine markedArchPoint w.embedding hpos ok a ?_
  intro h
  have hg : Good (fun i => φ (Q i)) (fun i j => φ (P i j)) := by
    intro i
    refine ⟨fun he => (good h i).1 (inj (he.trans (map_zero φ).symm)),?_⟩
    intro j
    exact ⟨fun he => ((good h i).2 j).1 (inj he),
      fun he => ((good h i).2 j).2 (inj (he.trans (map_neg φ _).symm))⟩
  have curve := bound F R hR w.embedding r.val N (fun i => φ (Q i))
    (fun i j => φ (P i j)) B c hg hn hu ht (hx h)
    (fun i j => by rw [← map_add]; exact hp h i j)
    (fun i j => by rw [← map_sub]; exact hm h i j)
  have he := exp_le_exp.mpr hH
  exact ⟨markedArchScalar w.embedding r hpos, hv h,
    fun i => (curve (a.W i) (.inl ⟨i,rfl⟩)).trans he,
    fun i => (curve (a.W' i) (.inr (.inl ⟨i,rfl⟩))).trans he,
    fun i j => (curve ((a.W i - a.U i j)⁻¹) (.inr (.inr ⟨i,j,rfl⟩))).trans he,
    fun i j => (hy h i j).1,fun i j => (hy h i j).2⟩

#print axioms actualArchJoinPhysical
end Q484.HeightFull

