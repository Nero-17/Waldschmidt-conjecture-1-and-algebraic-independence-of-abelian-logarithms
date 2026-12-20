import Q484.Katz.Entry77RowCut
import Q484.MixedFull.JetRowCosts
namespace Q484.HeightGrid
open Q484.Local Q484.Mixed Q484.Katz NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 2400000
variable {F I S Atom Term : Type} [Field F] [NumberField F] {d J : ℕ}

def jinPureBounds (support : S → (Fin d → ℕ) → Finset Term)
    (coeff : S → (Fin d → ℕ) → Term → F)
    (words : S → (Fin d → ℕ) → Term → List Atom) (x : Atom → F)
    (J : ℕ) (v : F → ℝ) (B : ℝ) (arch : Bool) : Prop :=
  ∃ (r : ℕ) (M H : ℝ), 1 ≤ M ∧ 0 ≤ H ∧ (∀ w, v (x w) ≤ M) ∧
    ∀ u k, (∑ j, k j) ≤ J →
      (∀ t ∈ support u k, v (coeff u k t) ≤ H ∧ (words u k t).length ≤ r) ∧
      (if arch then ((support u k).card:ℝ) else 1) * (H * M^r) ≤ B

private theorem jinPureBound {support : S → (Fin d → ℕ) → Finset Term}
    {coeff : S → (Fin d → ℕ) → Term → F}
    {words : S → (Fin d → ℕ) → Term → List Atom} {x : Atom → F}
    {v : F → ℝ} {B : ℝ} {arch : Bool}
    (h : jinPureBounds support coeff words x J v B arch)
    (one : v 1 = 1) (mul : ∀ a b, v (a*b) = v a * v b) (pos : ∀ a, 0 ≤ v a)
    (sum : ∀ (s : Finset Term) (g : Term → F) (b : ℝ), 0 ≤ b → (∀ t ∈ s, v (g t) ≤ b) →
      v (∑ t ∈ s, g t) ≤ (if arch then (s.card:ℝ) else 1) * b)
    (u : S) (k : Fin d → ℕ) (hk : (∑ j, k j) ≤ J) :
    v (entry77Expand (support u k) (coeff u k) (words u k) x) ≤ B := by
  obtain ⟨r,M,H,hm,hh,hx,hc⟩ := h
  obtain ⟨ht,hb⟩ := hc u k hk
  have hm' := zero_le_one.trans hm
  have hw (l : List Atom) : v (l.map x).prod ≤ M^l.length := by
    induction l with
    | nil => simp [one]
    | cons w l ih =>
      rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ',mul]
      exact mul_le_mul (hx w) ih (pos _) hm'
  refine le_trans (sum _ _ _ (mul_nonneg hh (pow_nonneg hm' r)) ?_) hb
  intro t h
  rw [mul]
  exact mul_le_mul (ht t h).1 ((hw _).trans (pow_le_pow_right₀ hm (ht t h).2)) (pos _) hh

theorem jinFiniteBound {support : S → (Fin d → ℕ) → Finset Term}
    {coeff : S → (Fin d → ℕ) → Term → F}
    {words : S → (Fin d → ℕ) → Term → List Atom} {x : Atom → F}
    (v : FinitePlace F) {B : ℝ}
    (h : jinPureBounds support coeff words x J v B false)
    (u : S) (k : Fin d → ℕ) (hk : (∑ j, k j) ≤ J) :
    v (entry77Expand (support u k) (coeff u k) (words u k) x) ≤ B := by
  refine jinPureBound h (map_one v) (map_mul v) (fun _ => apply_nonneg v _) ?_ u k hk
  intro s g b hb hs
  simp only [Bool.false_eq_true, if_false, one_mul]
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht]
    exact (map_add_le_max v _ _).trans (max_le (hs t (by simp))
      (ih fun i hi => hs i (Finset.mem_insert_of_mem hi)))

theorem jinInfiniteBound {support : S → (Fin d → ℕ) → Finset Term}
    {coeff : S → (Fin d → ℕ) → Term → F}
    {words : S → (Fin d → ℕ) → Term → List Atom} {x : Atom → F}
    (v : InfinitePlace F) {B : ℝ}
    (h : jinPureBounds support coeff words x J (fun z => ‖v.embedding z‖) B true)
    (u : S) (k : Fin d → ℕ) (hk : (∑ j, k j) ≤ J) :
    ‖v.embedding (entry77Expand (support u k) (coeff u k) (words u k) x)‖ ≤ B := by
  refine jinPureBound h (by simp) (by intros; simp [norm_mul]) (fun _ => norm_nonneg _) ?_ u k hk
  intro s g b _ hs
  simp only [map_sum, if_true]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hs).trans (by simp))


variable [Fintype S] [AddCommGroup I] [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

theorem entry75JinPureCosts (support : S → (Fin d → ℕ) → Finset Term)
    (coeff : S → (Fin d → ℕ) → Term → F)
    (words : S → (Fin d → ℕ) → Term → List Atom) (x : I → Atom → F)
    (J : ℕ) (R : ℝ) (c : ℕ) (cost recv arch : ℝ)
    (sample : Finset I) (p B : ℕ) (bad : FinitePlace F → Finset I)
    (bad' : InfinitePlace F → Finset I) (H : ℝ) (b : FinitePlace F → ℝ)
    (aa : InfinitePlace F → ℝ) (A Hbudget recvHeight aMax : ℝ) :

    sample.Nonempty → p^2 ≤ sample.card → R^31 ≤ (p:ℝ) →
    (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) →
    (∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c) →
    0 ≤ H → ballThreshold F + sample.card * H ≤ B * Real.log 2 →
    (∀ i, ∃ (f : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ a v) ∧
      (∀ v : FinitePlace F, jinPureBounds support coeff words (x i) J v (Real.exp (f v)) false) ∧
      (∀ v : InfinitePlace F, jinPureBounds support coeff words (x i) J (fun z => ‖v.embedding z‖) (Real.exp (a v)) true) ∧
      ∀ s, coefficientCost s f a ≤ H) →
    (∀ (v : FinitePlace F) i, i ∉ bad v → jinPureBounds support coeff words (x i) J v ((2:ℝ)^b v) false) →
    (∀ (v : InfinitePlace F) i, i ∉ bad' v → jinPureBounds support coeff words (x i) J (fun z => ‖v.embedding z‖) ((2:ℝ)^aa v) true) →

    0 ≤ A → 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A →
    (∀ w, 0 ≤ b w) → (∀ w, 0 ≤ aa w) →
    (∀ s, coefficientCost s b aa ≤ Hbudget) →
    (∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v))) →
    (∀ v, aa v ≤ aMax) →
    (B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 ≤ cost →
    max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv →
    (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch →
    jetRowCosts q place J (fun u y k (_ : Unit) => entry77Expand (support u k) (coeff u k)
      (words u k) (x y)) R c cost recv arch := by
  intro hs hp hr hf hi hH hB env fin inf hA hcount hb ha hcost hrecv hmax hc hrec har
  refine ⟨sample,p,B,bad,bad',H,b,aa,A,Hbudget,recvHeight,aMax,hs,hp,hr,hf,hi,hH,hB,
    ?_,?_,?_,hA,hcount,hb,ha,hcost,hrecv,hmax,hc,hrec,har⟩
  · intro i
    obtain ⟨f,a,hf',ha',hfin,hinf,h⟩ := env i
    refine ⟨f,a,hf',ha',?_,?_,h⟩
    · rintro v _ ⟨u,k,hk,_,rfl⟩
      exact jinFiniteBound v (hfin v) u k hk
    · rintro v _ ⟨u,k,hk,_,rfl⟩
      exact jinInfiniteBound v (hinf v) u k hk
  · exact fun v u i hi k hk _ => jinFiniteBound v (fin v i hi) u k hk
  · exact fun v u i hi k hk _ => jinInfiniteBound v (inf v i hi) u k hk
#print axioms entry75JinPureCosts
end Q484.HeightGrid

