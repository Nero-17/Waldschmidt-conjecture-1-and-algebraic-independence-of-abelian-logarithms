import Q484Recovery018
import JPackSevenOverlapKernel
open Q484.Main
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false

theorem n7_recovery020_change {R X L O I Y : Type} [CommRing R] [Field L]
    [CommRing O] [TopologicalSpace Y]
    (e : X → R →+* L) (sep : ∀ b, (∀ x, e x b = 0) → b = 0)
    (t : R) (a : I → R) (c : O →+* R) (q : MvPolynomial I O)
    (u : Localization.Away t)
    (hu : algebraMap R (Localization.Away t) t * u = 1)
    (integral : Set Y) (value : Y → MvPolynomial I O →+* L)
    (closed : IsClosed {y | value y q = 0})
    (kernel : ∀ y ∈ integral, value y q = 0)
    (overlap : ∀ x, e x t ≠ 0 → ∃ y ∈ closure integral,
      value y = n7_chart_map ((e x).comp c) (fun i => e x (a i) / e x t)) :
    let m := algebraMap R (Localization.Away t)
    n7_chart_map (m.comp c) (fun i => m (a i) * u) q = 0 := by
  apply n7_overlap_kernel e sep t a c q u hu
  intro x hx
  obtain ⟨y,hy,he⟩ := overlap x hx
  rw [← he]
  exact (closure_minimal (show integral ⊆ {z | value z q = 0} from kernel) closed) hy

end Q484.PackSeven
