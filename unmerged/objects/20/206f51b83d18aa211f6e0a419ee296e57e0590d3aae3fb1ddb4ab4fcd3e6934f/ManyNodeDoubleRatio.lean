import Q484.JointCrystal.ManyNodeFrameDoublePhysical
import Q484.SingleCrystal.ChainShiftJetGeometry
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.MovingCompare Q484.Local
open scoped Classical
set_option maxHeartbeats 1800000
variable {F I : Type} [Field F] {J : I → Type}
local notation "Lab" => Labels J
local notation "Void" => (fun _ : Fin 2 => Empty)

theorem doubleGridJoin_ratio (a : Values (F:=F) Lab) (d : Values (F:=F) Void)
    (ok ok₁ ok₀ : Prop) (h : ok ↔ ok₁ ∧ ok₀) (j : Unit × P Lab) :
    ∃ k : (Unit × P Lab) ⊕ (Unit × P Void),
      Sum.elim (ratio (point ok₁ a)) (ratio (point ok₀ d)) k =
        ratio (point ok (doubleGridJoin a d)) j := by
  by_cases ho : ok
  · obtain ⟨h₁,h₀⟩ := h.mp ho
    rcases j with ⟨_,_|(_|⟨i,l⟩|⟨⟨i,j⟩,l⟩)⟩
    · exact ⟨.inl ((),none),by simp [ratio,denom,point,h₁,ho]⟩
    · exact ⟨.inl (x₀ Lab),by simp [x₀,ratio,denom,point,h₁,ho,coord,doubleGridJoin]⟩
    · rcases i with i|⟨_|_,i⟩
      · refine ⟨.inl ((),some (.inr (.inl (.inl i,l)))),?_⟩
        simp [ratio,denom,point,h₁,ho,coord,doubleGridJoin,doubleGridReplace]
      · refine ⟨.inr ((),some (.inr (.inl (i,l)))),?_⟩
        simp [ratio,denom,point,h₀,ho,coord,doubleGridJoin,doubleGridReplace]
      · refine ⟨.inl ((),some (.inr (.inl (.inr (true,i),l)))),?_⟩
        simp [ratio,denom,point,h₁,ho,coord,doubleGridJoin,doubleGridReplace]
    · cases i with
      | inl i =>
        refine ⟨.inl ((),some (.inr (.inr (⟨.inl i,j⟩,l)))),?_⟩
        simp [ratio,denom,point,h₁,ho,coord,doubleGridJoin,doubleGridReplace]
      | inr i => exact Empty.elim j
  · by_cases h₁ : ok₁
    · have h₀ : ¬ok₀ := fun hh => ho (h.mpr ⟨h₁,hh⟩)
      exact ⟨.inr ((),none),by simp [ratio,denom,point,h₀,ho]⟩
    exact ⟨.inl ((),none),by simp [ratio,denom,point,h₁,ho]⟩

def shiftGeometryRestrict {T V W : Type} [NumberField F] [AddCommGroup T] [Fintype T] [DecidableEq T]
    {c : ℕ} {R A B H : ℝ} {x : T → V → F} (y : T → W → F)
    (h : ∀ t j, ∃ i, x t i = y t j) (u : ChainShiftJetGeometry c R A B H x) :
    ChainShiftJetGeometry c R A B H y := by
  refine { u with row := ?_, archBound := ?_, finBound := ?_ }
  · intro t
    obtain ⟨f,r,hf,hr,fin,inf,cost⟩ := u.row t
    have sub : ∀ z, (∃ j, y t j = z) → ∃ i, x t i = z := by
      rintro z ⟨j,rfl⟩
      exact h t j
    exact ⟨f,r,hf,hr,fun v z hz => fin v z (sub z hz),fun v z hz => inf v z (sub z hz),cost⟩
  · intro v t ht j
    obtain ⟨i,hi⟩ := h t j
    rw [← hi]
    exact u.archBound v t ht i
  · intro incidence f hf inj
    obtain ⟨b,hb,cost,bd⟩ := u.finBound f hf inj
    refine ⟨b,hb,cost,?_⟩
    intro v t ht j
    obtain ⟨i,hi⟩ := h t j
    rw [← hi]
    exact bd v t ht i
#print axioms doubleGridJoin_ratio
#print axioms shiftGeometryRestrict
end Q484.JointCrystal
