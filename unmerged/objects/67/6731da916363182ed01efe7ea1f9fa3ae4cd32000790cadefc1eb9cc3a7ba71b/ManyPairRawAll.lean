import Q484.HeightFull.MarkedJetReceiveGood
import Q484.ReceivingFull.MarkedDyadic
import Q484.HeightDisk.TorsionNorm
import Q484.HeightFull.MarkedProjection

namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.HeightFull Q484.HeightDisk Q484.Mixed MvPolynomial
open scoped Classical
set_option maxHeartbeats 2200000
variable {S K F L U : Type} [Fintype S] [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra K F] [NontriviallyNormedField L] [IsUltrametricDist L] [CharZero L]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (σ : F →+* L)
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
local notation "Vars" => (Unit × P Lab)

theorem manyPairRawNormXYZ (ok : Prop) (a : Values (F:=F) Lab)
    (ha : ok → a.X = 0)
    (hxyz : ok → ∀ i, ‖σ (a.W i)‖ ≤ (p:ℝ)^2 ∧
      ‖σ (a.W' i)‖ ≤ (p:ℝ)^2 ∧ ‖σ (a.B i)‖ ≤ (p:ℝ)^2) :
    ∀ j, ‖σ (ratio (point ok a) j)‖ ≤ Real.exp (2*Real.log p) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have he : Real.exp (2*Real.log p) = (p:ℝ)^2 := by
    rw [two_mul,Real.exp_add,Real.exp_log (by linarith : 0 < (p:ℝ)),sq]
  intro j
  rw [he]
  by_cases ho : ok
  · rcases j with ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
    · simpa [ratio,point,denom,ho] using one_le_pow₀ hp (n:=2)
    · simp [ratio,point,denom,ho,coord,ha ho,sq_nonneg]
    · obtain ⟨hx,hy,hb⟩ := hxyz ho i
      fin_cases r <;> simp [ratio,point,denom,ho,coord] <;> assumption
    · exact Empty.elim j
  · simp [ratio,point,denom,ho,sq_nonneg]

theorem manyPairRawNormAll {n : ℕ} (ok : Prop) (a : Values (F:=F) Lab)
    (ha : ok → a.X = 0)
    (hxyz : ok → ∀ i, ‖σ (a.W i)‖ ≤ (p:ℝ)^2 ∧
      ‖σ (a.W' i)‖ ≤ (p:ℝ)^2 ∧ ‖σ (a.B i)‖ ≤ (p:ℝ)^2)
    (W : Fin n → Vars → MvPolynomial Vars K) (q : U → MvPolynomial Vars K)
    (J d e bits : ℕ) (G : ℝ) (hG : 0 ≤ G) (im : K) (him : im^2 = -1)
    (hd : ∀ u, (q u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : ∀ u m, ∃ x y : ℤ, (2:K)^bits * (q u).coeff m = (x:K)+(y:K)*im)
    (hw : ∀ i j m, ‖σ (algebraMap K F ((W i j).coeff m))‖ ≤ Real.exp G)
    (u : U) (k : Fin n → ℕ) (hk : ∑ i, k i ≤ J) :
    ‖σ (jetAtPoint (denom Lab) W q (point ok a) u k)‖ ≤
      (2:ℝ)^(((bits:ℝ)*Real.log 2+d*(2*Real.log p)+J*(G+e*(2*Real.log p)+Real.log p))/Real.log 2) := by
  rcases jetAtPoint_eval (denom Lab) W q (point ok a) u k with h|h
  · rw [h,map_zero,norm_zero]; positivity
  rw [← h,← expToBits]
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  refine jetReceiveValue p σ _ _ (ratio (point ok a)) J d e (bits*Real.log 2) G (2*Real.log p)
    (by positivity) hG (mul_nonneg (by norm_num) (Real.log_nonneg hp)) ?_ ?_ ?_ ?_
    (manyPairRawNormXYZ p σ ok a ha hxyz) u k hk
  · intro v
    simpa only [totalDegree,support_map_of_injective _ (algebraMap K F).injective] using hd v
  · intro i j
    simpa only [totalDegree,support_map_of_injective _ (algebraMap K F).injective] using he i j
  · intro v m
    rw [coeff_map,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    exact Q484.ReceivingFull.marked_dyadic_bound p (σ.comp (algebraMap K F)) him bits (hq v m)
  · intro i j m
    rw [coeff_map]
    exact hw i j m

theorem manyPairRawFourth {N : ℕ} (hN : ¬ p ∣ N) (x : L)
    (hx : ‖12*(N:L)^4*x‖ ≤ 1) : ‖12*(N:L)^3*x‖ ≤ 1 := by
  have hn : ‖(N:L)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L) N, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hN)
  simpa only [norm_mul,norm_pow,hn,one_pow] using hx

theorem manyPairRawXYZ {N : ℕ} (hN : ¬ p ∣ N) (ok : Prop) (a : Values (F:=F) Lab)
    (ha : ok → a.X = 0)
    (hxyz : ok → ∀ i, ‖12*(N:L)^4*σ (a.W i)‖ ≤ 1 ∧
      ‖12*(N:L)^4*σ (a.W' i)‖ ≤ 1 ∧ ‖12*(N:L)^4*σ (a.B i)‖ ≤ 1) :
    ∀ j, ‖σ (ratio (point ok a) j)‖ ≤ Real.exp (2*Real.log p) := by
  refine manyPairRawNormXYZ p σ ok a ha ?_
  intro ho i
  obtain ⟨hx,hy,hb⟩ := hxyz ho i
  exact torsion_norm_xyz p hN (manyPairRawFourth p hN _ hx)
    (manyPairRawFourth p hN _ hy) (manyPairRawFourth p hN _ hb)

theorem manyPairRawAll {N n : ℕ} (hN : ¬ p ∣ N) (ok : Prop) (a : Values (F:=F) Lab)
    (ha : ok → a.X = 0)
    (hxyz : ok → ∀ i, ‖12*(N:L)^4*σ (a.W i)‖ ≤ 1 ∧
      ‖12*(N:L)^4*σ (a.W' i)‖ ≤ 1 ∧ ‖12*(N:L)^4*σ (a.B i)‖ ≤ 1)
    (W : Fin n → Vars → MvPolynomial Vars K) (q : U → MvPolynomial Vars K)
    (J d e bits : ℕ) (G : ℝ) (hG : 0 ≤ G) (im : K) (him : im^2 = -1)
    (hd : ∀ u, (q u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : ∀ u m, ∃ x y : ℤ, (2:K)^bits * (q u).coeff m = (x:K)+(y:K)*im)
    (hw : ∀ i j m, ‖σ (algebraMap K F ((W i j).coeff m))‖ ≤ Real.exp G)
    (u : U) (k : Fin n → ℕ) (hk : ∑ i, k i ≤ J) :
    ‖σ (jetAtPoint (denom Lab) W q (point ok a) u k)‖ ≤
      (2:ℝ)^(((bits:ℝ)*Real.log 2+d*(2*Real.log p)+J*(G+e*(2*Real.log p)+Real.log p))/Real.log 2) := by
  refine manyPairRawNormAll p σ ok a ha ?_ W q J d e bits G hG im him hd he hq hw u k hk
  intro ho i
  obtain ⟨hx,hy,hb⟩ := hxyz ho i
  exact torsion_norm_xyz p hN (manyPairRawFourth p hN _ hx)
    (manyPairRawFourth p hN _ hy) (manyPairRawFourth p hN _ hb)

#print axioms manyPairRawNormAll
#print axioms manyPairRawXYZ
#print axioms manyPairRawAll
end Q484.JointCrystal
