import Q484.Katz.Entry77JetPoint
import Q484.Katz.Entry77FixedMarkLong
namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull Q484.CrystalFull MvPowerSeries
open scoped Classical
variable {K L R : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [Field L] {d : ℕ} [CommRing R]
set_option maxHeartbeats 2400000
set_option Elab.async false

noncomputable def entry77MarkValues {F : Type} [Field F] (σ : F →+* K) (v : Values (F:=F) Entry77Labels)
    (j : Fin 2 × Fin 3) : K :=
  ![σ (v.W (none,j.1)),σ (v.W' (none,j.1)),σ (v.B (none,j.1))] j.2

theorem entry77FixedMarkBounds {F : Type} [Field F] (σ : F →+* K) (v : Values (F:=F) Entry77Labels)
    {A : ℝ} (h : ∀ j, ‖entry77MarkValues σ v j‖ ≤ A) :
    (∀ j, ‖σ (v.W (none,j))‖ ≤ A) ∧ (∀ j, ‖σ (v.W' (none,j))‖ ≤ A) ∧
    (∀ j, ‖σ (v.B (none,j))‖ ≤ A) :=
  ⟨fun j => h (j,0),fun j => h (j,1),fun j => h (j,2)⟩
#print axioms entry77FixedMarkBounds
end Q484.Katz
