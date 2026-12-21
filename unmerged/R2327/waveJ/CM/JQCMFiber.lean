import JQCMSection
import JMCMProduct
import JLCMTorusFiber
import JLCMAlgebraic
import JLCMModel
import JLCMRoots

open Filter Finset
open scoped Topology
namespace Q484.JointCrystal

theorem cm_full_torus_fiber_of_series (F L : Type*) [NormedField F] [CharZero F]
    [Field L] [CharZero L] [IsAlgClosed L] (σ : L →+* F)
    {I V G B : Type*} [Finite I] [AddCommGroup V] [AddCommGroup G]
    [AddCommGroup B] 
    (p : V →+ G) (onto : Function.Surjective p) [Module F p.ker]
    (n : ℕ) (hn : 0 < n) (ζ : Lˣ) (hζ : IsPrimitiveRoot (ζ : L) n)
    (ι : (I → Additive Fˣ) →+ G) (π : G →+ B)
    (inj : Function.Injective ι)
    (exactness : ∀ g : G, π g = 0 ↔ ∃ k, ι k = g)
    (hn2 : 2 ≤ n)
    (hu : ∀ x y : F, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (label : localTorsion n B ≃ (ZMod n × ZMod n))
    (chart : B → (I → Fˣ) → G)
    (proj : ∀ b, b ≠ 0 → ∀ t, π (chart b t) = b)
    (H : localTorsion n B → I → Fˣ)
    (graph : ∀ a b : localTorsion n B, a ≠ 0 → b ≠ 0 → a+b ≠ 0 →
      ∃ out : I → Fˣ,
        chart a.val (H a) + chart b.val (H b) = chart (a+b).val out ∧
        ∀ i, ∃ u v w z : ℕ → F, ∃ d e : F,
          Tendsto (fun k => ∑ j ∈ range k, u j) atTop (𝓝 (d * (H (a+b) i : F))) ∧
          Tendsto (fun k => ∑ j ∈ range k, v j) atTop (𝓝 e) ∧
          Tendsto (fun k => ∑ j ∈ range k, w j) atTop (𝓝 (e * (out i : F))) ∧
          Tendsto (fun k => ∑ j ∈ range k, z j) atTop (𝓝 d) ∧
          d ≠ 0 ∧ e ≠ 0 ∧ cm_triangle u v = cm_triangle w z) 
    {E D C : Type*} [AddCommGroup E] [AddCommGroup D] [AddCommGroup C]
    (r : E →+ D) (surj : Function.Surjective r) [Module L r.ker]
    (i : (I → Additive Lˣ) →+ D) (q : D →+ C) (hi : Function.Injective i)
    (hq : Function.Surjective q)
    (ker : ∀ d : D, q d = 0 ↔ ∃ a, i a = d)
    (hc : Function.Surjective (fun c : C => n • c))
    (base : {c : C // n • c = 0} ≃ (ZMod n × ZMod n))
    (j : E →+ V) (embedding : Function.Injective j)
    (x : E) (y : V) (hy : n • y = j x) :
    ∃! z : E, n • z = x ∧ j z = y := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s, split, _⟩ :=
    cm_section_of_chart_series hu n hn2 label π chart proj H graph
  exact cm_full_torus_fiber F L σ p onto n hn ζ hζ ι π inj exactness s split
    label r surj i q hi hq ker hc base j embedding x y hy

end Q484.JointCrystal
