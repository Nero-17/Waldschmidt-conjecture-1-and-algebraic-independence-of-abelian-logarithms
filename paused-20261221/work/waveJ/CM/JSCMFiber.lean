import JSCMGraph
import JQCMSection
import JMCMProduct
import JLCMTorusFiber
import JLCMAlgebraic
import JLCMModel
import JLCMRoots

open Filter Finset
open scoped Topology
namespace Q484.JointCrystal

theorem cm_full_torus_fiber_of_disk {K : Type*} [Field K] (F L : Type*) [NormedField F] [CompleteSpace F] [CharZero F]
    [Field L] [CharZero L] [IsAlgClosed L] (σ : L →+* F) (arch : K →+* ℂ) (loc : K →+* F)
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
    (c : B → B → I → Fˣ)
    (law : ∀ a b, a ≠ 0 → b ≠ 0 → a+b ≠ 0 →
      ∀ t u, chart a t + chart b u = chart (a+b) (t*u*c a b))
    (H : localTorsion n B → I → Fˣ) (q : I → F)
    (data : ∀ a b : localTorsion n B, a ≠ 0 → b ≠ 0 → a+b ≠ 0 →
      ∀ i, ∃ u v w z : ℕ → K, ∃ C R : ℝ,
      0 ≤ R ∧ R * ‖q i‖ < 1 ∧
      (∀ j, ‖loc (u j)‖ ≤ C*R^j ∧ ‖loc (v j)‖ ≤ C*R^j ∧
        ‖loc (w j)‖ ≤ C*R^j ∧ ‖loc (z j)‖ ≤ C*R^j) ∧
      (∀ k, (∑ j ∈ range (k+1), arch (u j) * arch (v (k-j))) =
        ∑ j ∈ range (k+1), arch (w j) * arch (z (k-j))) ∧
      (∑' j, loc (u j) * q i ^ j) =
        (∑' j, loc (z j) * q i ^ j) * (H (a+b) i : F) ∧
      (∑' j, loc (w j) * q i ^ j) =
        (∑' j, loc (v j) * q i ^ j) * ((H a * H b * c a.val b.val) i : F) ∧
      (∑' j, loc (z j) * q i ^ j) ≠ 0 ∧ (∑' j, loc (v j) * q i ^ j) ≠ 0) 
    {E D C : Type*} [AddCommGroup E] [AddCommGroup D] [AddCommGroup C]
    (r : E →+ D) (surj : Function.Surjective r) [Module L r.ker]
    (i : (I → Additive Lˣ) →+ D) (quotient : D →+ C) (hi : Function.Injective i)
    (hq : Function.Surjective quotient)
    (ker : ∀ d : D, quotient d = 0 ↔ ∃ a, i a = d)
    (hc : Function.Surjective (fun c : C => n • c))
    (base : {c : C // n • c = 0} ≃ (ZMod n × ZMod n))
    (j : E →+ V) (embedding : Function.Injective j)
    (x : E) (y : V) (hy : n • y = j x) :
    ∃! z : E, n • z = x ∧ j z = y := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s, split, _⟩ :=
    cm_section_of_disk arch loc hu n hn2 label π chart proj c law H q data
  exact cm_full_torus_fiber F L σ p onto n hn ζ hζ ι π inj exactness s split
    label r surj i quotient hi hq ker hc base j embedding x y hy

end Q484.JointCrystal

