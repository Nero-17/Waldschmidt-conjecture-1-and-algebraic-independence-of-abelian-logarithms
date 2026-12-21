import Q484.CrystalFull.FrameWindowPole22
import Q484.HeightFull.ChosenJinBadArch

namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Local Q484.Geometry
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1800000

theorem frameWindowShift22 (D : ArchGridsSource) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {K F : Type} [Field K] [NumberField K]
      [Field F] [NumberField F] [Algebra K F] (M : ManyNodeVectorModel K)
      {τ : F →+* ℂ} {X : M.A.pointsOver F → F} (e : D.Embed M τ X)
      {J : Type} (P : J → M.A.pointsOver F),
      ∃ pole : Option (Bool × J) → ℂ, pole none = 0 ∧
        (∀ j, D.π (pole (some (true,j))) = e.emb (P j) ∧
          D.π (pole (some (false,j))) = -e.emb (P j)) ∧
        ∀ (ε : ℝ), 0 < ε → ∀ (r : ℂ) (y : M.A.pointsOver F), D.π r = e.emb y →
          (H / ε^2 < ‖τ (X y)‖ ∨ ∃ j,
            H / ε^2 < ‖τ (X (y + P j))‖ ∨ H / ε^2 < ‖τ (X (y - P j))‖) →
          ∃ i, ∃ k l : ℤ, dist r (pole i + (k : ℝ) • D.P.a + (l : ℝ) • D.P.b) < ε := by
  obtain ⟨H,hH,run⟩ := frameWindowPoleBound22 D
  refine ⟨H,hH,?_⟩
  intro K F _ _ _ _ _ M τ X e J P
  choose q hq using fun j => D.onto (e.emb (P j))
  let pole : Option (Bool × J) → ℂ := fun i => match i with
    | none => 0
    | some (b,j) => if b then q j else -q j
  refine ⟨pole,rfl,fun j => by simp [pole,hq],?_⟩
  intro ε he r y hr big
  have hit := run e.emb (fun b => τ (X b)) e.xeq he
  rcases big with h | ⟨j,h | h⟩
  · exact ⟨none,hit y r (pole none) (by simp [pole,hr]) h⟩
  · exact ⟨some (false,j),hit (y + P j) r (pole (some (false,j)))
      (by simp [pole,hr,hq]) h⟩
  · exact ⟨some (true,j),hit (y - P j) r (pole (some (true,j)))
      (by simp [pole,hr,hq]) h⟩

#print axioms frameWindowShift22
end Q484.JointCrystal
