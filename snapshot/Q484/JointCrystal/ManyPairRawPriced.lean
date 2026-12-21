import Q484.JointCrystal.ManyPairRawAll
import Q484.JointCrystal.ManyPairMovingFieldPrice
import Q484.Division.IntegralNorm

namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.HeightFull Q484.Smooth Q484.CrystalFull MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 2400000
variable {S K : Type} [Fintype S] [DecidableEq S] [Field K] [NumberField K]
  (p : ℕ) [Fact p.Prime] {n : ℕ} (h : Fin n ≃ Letter S)
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
local notation "Vars" => (Unit × P Lab)

theorem manyPairRawFieldDen {F L : Type} [Field F] [NumberField F] [NontriviallyNormedField L]
    [IsUltrametricDist L] [CharZero L] [NormedAlgebra ℚ_[p] L] (σ : F →+* L)
    {a : ℕ} (ha : 0 < a) {x : F} (hx : IdealClears (Ideal.span {(a : 𝓞 F)}) x) :
    ‖σ x‖ ≤ Real.exp (Real.log (max 1 ‖(a : ℚ_[p])‖⁻¹)) := by
  obtain ⟨b,hb⟩ := hx (a:𝓞 F) (Ideal.subset_span (Set.mem_singleton _))
  have hn := Q484.Division.integral_norm_le_one σ b
  rw [← hb,map_natCast,map_mul,map_natCast,norm_mul] at hn
  have he : ‖(a:L)‖ = ‖(a:ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] L) a,norm_algebraMap']
  rw [Real.exp_log (by positivity),← he]
  apply le_trans _ (le_max_right _ _)
  have hpos : 0 < ‖(a:L)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr ha.ne')
  rw [← one_div,le_div_iff₀ hpos,mul_comm]
  exact hn

theorem manyPairRawPriced (A : Option S → Polynomial K) (t : K) (prime : ℕ) [Fact prime.Prime] :
    let W := fun l => frameManyW (fun j => (A j.1).eval t) (fun _ j => Empty.elim j) (manyPairUnit h K l)
    ∃ (e : ℕ) (G : ℝ), 0 ≤ G ∧
    ∀ {F L U : Type} [Field F] [NumberField F] [Algebra K F]
      [NontriviallyNormedField L] [IsUltrametricDist L] [CharZero L] [NormedAlgebra ℚ_[prime] L]
      (σ : F →+* L) {N : ℕ} (_hN : ¬ prime ∣ N) (ok : Prop) (a : Values (F:=F) Lab)
      (_ha : ok → a.X = 0)
      (_hxyz : ok → ∀ i, ‖12*(N:L)^4*σ (a.W i)‖ ≤ 1 ∧
        ‖12*(N:L)^4*σ (a.W' i)‖ ≤ 1 ∧ ‖12*(N:L)^4*σ (a.B i)‖ ≤ 1)
      (q : U → MvPolynomial Vars K)
      (J d bits : ℕ) (im : K) (_him : im^2 = -1)
      (_hd : ∀ u, (q u).totalDegree ≤ d)
      (_hq : ∀ u m, ∃ x y : ℤ, (2:K)^bits * (q u).coeff m = (x:K)+(y:K)*im)
      (u : U) (k : Fin n → ℕ) (_hk : ∑ i, k i ≤ J),
    ‖σ (Q484.HeightFull.jetAtPoint (denom Lab) W q (point ok a) u k)‖ ≤
      (2:ℝ)^(((bits:ℝ)*Real.log 2+d*(2*Real.log prime)+J*(G+e*(2*Real.log prime)+Real.log prime))/Real.log 2) := by
  intro W
  obtain ⟨e,b,_,hb,_,he,hF⟩ := manyPairMovingFieldPrice h (fun j => (A j.1).eval t)
  refine ⟨e,Real.log (max 1 ‖(b:ℚ_[prime])‖⁻¹),Real.log_nonneg (le_max_left _ _),?_⟩
  intro F L U _ _ _ _ _ _ _ σ N hN ok a ha hxyz q J d bits im him hd hq u k hk
  exact manyPairRawAll prime σ hN ok a ha hxyz W q J d e bits _
    (Real.log_nonneg (le_max_left _ _)) im him hd he hq
    (fun i j m => manyPairRawFieldDen prime σ hb ((hF F).2.2.1 i j m)) u k hk

#print axioms manyPairRawFieldDen
#print axioms manyPairRawPriced
end Q484.JointCrystal
