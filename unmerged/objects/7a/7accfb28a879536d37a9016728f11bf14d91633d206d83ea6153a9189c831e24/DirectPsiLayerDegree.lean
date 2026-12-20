import Q484.SignedFull.DirectPsiHom
namespace Q484.Signed.Direct
open MvPolynomial
open scoped Classical
variable {V A F : Type} [Field F]
def PsiLayerDegree (P : PowerSeries (MvPolynomial V (MvPolynomial A F))) (a b : ℕ) : Prop :=
  ∀ h t, ((PowerSeries.coeff h P).coeff t).totalDegree ≤ a*h+b
namespace PsiLayerDegree
variable {P Q : PowerSeries (MvPolynomial V (MvPolynomial A F))} {a b c : ℕ}

theorem mono (hp : PsiLayerDegree P a b) (h : b ≤ c) : PsiLayerDegree P a c :=
  fun n t => (hp n t).trans (Nat.add_le_add_left h _)

theorem add (hp : PsiLayerDegree P a b) (hq : PsiLayerDegree Q a b) :
    PsiLayerDegree (P+Q) a b := by
  intro h t
  rw [map_add, MvPolynomial.coeff_add]
  exact (totalDegree_add _ _).trans (max_le (hp h t) (hq h t))

theorem mul (hp : PsiLayerDegree P a b) (hq : PsiLayerDegree Q a c) :
    PsiLayerDegree (P*Q) a (b+c) := by
  intro h t
  rw [PowerSeries.coeff_mul,coeff_sum]
  refine totalDegree_finsetSum_le fun ij hij => ?_
  have he : ij.1 + ij.2 = h := by simpa using hij
  rw [coeff_mul]
  refine totalDegree_finsetSum_le fun uv _ => ?_
  refine (totalDegree_mul _ _).trans ((Nat.add_le_add (hp ij.1 uv.1) (hq ij.2 uv.2)).trans ?_)
  rw [← he,Nat.mul_add]
  omega

theorem one : PsiLayerDegree (1 : PowerSeries (MvPolynomial V (MvPolynomial A F))) a 0 := by
  intro h t
  rw [PowerSeries.coeff_one]
  split
  · rw [coeff_one]; split <;> simp
  · simp

theorem pow (hp : PsiLayerDegree P a b) (n : ℕ) : PsiLayerDegree (P^n) a (n*b) := by
  induction n with
  | zero => simpa using (one (V:=V) (A:=A) (F:=F) (a:=a))
  | succ n ih => simpa only [pow_succ,Nat.succ_mul] using ih.mul hp

theorem sum {I : Type} (s : Finset I) (f : I → PowerSeries (MvPolynomial V (MvPolynomial A F)))
    (hf : ∀ i ∈ s, PsiLayerDegree (f i) a b) : PsiLayerDegree (∑ i ∈ s, f i) a b := by
  intro h t
  rw [map_sum,coeff_sum]
  exact totalDegree_finsetSum_le fun i hi => hf i hi h t

theorem prod {I : Type} (s : Finset I) (f : I → PowerSeries (MvPolynomial V (MvPolynomial A F)))
    (d : I → ℕ) (hf : ∀ i ∈ s, PsiLayerDegree (f i) a (d i)) :
    PsiLayerDegree (∏ i ∈ s, f i) a (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (V:=V) (A:=A) (F:=F) (a:=a))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem eval₂Hom {I R : Type} [CommSemiring R]
    (φ : R →+* PowerSeries (MvPolynomial V (MvPolynomial A F)))
    (x : I → PowerSeries (MvPolynomial V (MvPolynomial A F))) (p : MvPolynomial I R)
    (hc : ∀ r, PsiLayerDegree (φ r) a c) (hx : ∀ i, PsiLayerDegree (x i) a b) :
    PsiLayerDegree (MvPolynomial.eval₂Hom φ x p) a (c+p.totalDegree*b) := by
  conv => arg 1; rw [p.as_sum,map_sum]
  refine sum _ _ fun m hm => ?_
  rw [eval₂Hom_monomial]
  refine (hc _).mul ?_
  refine (prod _ _ (fun i => m i*b) (fun i _ => (hx i).pow (m i))).mono ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right b (le_totalDegree hm)

#print axioms eval₂Hom
end PsiLayerDegree
end Q484.Signed.Direct


