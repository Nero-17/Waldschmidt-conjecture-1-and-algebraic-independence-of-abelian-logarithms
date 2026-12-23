import Q484.CrystalFull.Deuring72Fixed
import Q484.CrystalFull.Deuring72Tate

namespace Q484.Crystal
open PowerSeries IsLocalRing

/-- N23fixed 在选定 s 后调用 n23_tate_fixed_shift，将同一 z、f、m 和 a 交给 N23cm。
原件回接时以实际模曲线及 Tate 数据消去 x 至 uniformize，以泛纤维特化消去 generic，
以标记同构及良约化模型消去 fixed、compose、sp 和 red。 -/
theorem n23_tate_fixed_shift {A F K S : Type*}
    [CommRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    [Field F] [NormedField K] [Algebra F K] [CompleteSpace K] [IsAlgClosed K]
    [Ring S] (i : A →+* F) (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hb : ∀ a, ‖algebraMap F K (i a)‖ ≤ 1)
    (hr : ∀ a, residue A a = 0 → ‖algebraMap F K (i a)‖ < 1)
    (s : PowerSeries A) (hzero : residue A (constantCoeff s) = 0)
    (α : S) (ns : ∀ n : ℤ, α ≠ n) (m : ℤ)
    {k B G L D : Type*} [Field k] [IsAlgClosed k]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Field G] [Algebra k G] [Field L] [Algebra k L]
    [Ring D] (E : (G →ₐ[k] L) → Type*) [∀ f, AddCommGroup (E f)]
    [∀ f, Module D (E f)] [∀ f, FaithfulSMul D (E f)]
    (x : B →ₐ[k] k) (u : B) (hn : u ≠ 0) (hz : x u = 0)
    (j : B) (ι : B →ₐ[k] G) (hi : Function.Injective ι)
    (T : k → Type*) [∀ b, Finite (T b)]
    (basis : ∀ b, {φ : B →ₐ[k] k // φ j = b} → T b × T b)
    (rigid : ∀ b, Function.Injective (basis b))
    (v : L → ℝ) (t : L) (pole : 1 < v t)
    (extend : Transcendental k (ι j) → ∃ f : G →ₐ[k] L, f (ι j) = t)
    (uniformize : ∀ f : G →ₐ[k] L, 1 < v (f (ι j)) →
      ∃ π : Lˣ → E f, Function.Surjective π ∧
        (∀ a (n : ℤ), π (a ^ n) = n • π a) ∧
        (∀ r : D, ∃ n : ℤ, ∀ a, r • π a = π (a ^ n)))
    (generic : s.map (residue A) - X = 0 →
      ∃ (r : D) (σ : D →+* S), σ r = α + (m : S))
    (R : K → Type*) [∀ z, Ring (R z)] (sp : ∀ z, R z →+* S)
    (Iso : K → Type*) (fixed : ∀ z : K, ‖z‖ < 1 →
      HasSum (fun n : ℕ => algebraMap F K (i (s.coeff n)) * z ^ n) z → Nonempty (Iso z))
    (compose : ∀ z, Iso z → R z) (red : ∀ z f, sp z (compose z f) = α + (m : S)) :
    ∃ z : K, ‖z‖ < 1 ∧ HasSum (fun n : ℕ => algebraMap F K (i (s.coeff n)) * z ^ n) z ∧
      IsAlgebraic F z ∧ FiniteDimensional F (IntermediateField.adjoin F ({z} : Set K)) ∧
      ∃ f : Iso z, ∃ a : R z, a = compose z f - (m : R z) ∧ sp z a = α ∧
        ∀ n : ℤ, a ≠ n := by
  have hne : s.map (residue A) - X ≠ 0 := by
    intro he
    obtain ⟨r, σ, hσ⟩ := generic he
    obtain ⟨n, hn'⟩ := deuring72_scalar_at_pole E x u hn hz j ι hi T basis rigid
      v t pole extend uniformize r
    rw [hn', map_intCast] at hσ
    apply ns (n - m)
    rw [Int.cast_sub, hσ, add_sub_cancel_right]
  exact deuring72_fixed_nonscalar i ultra hb hr s hzero hne α ns m R sp Iso fixed compose red

end Q484.Crystal
