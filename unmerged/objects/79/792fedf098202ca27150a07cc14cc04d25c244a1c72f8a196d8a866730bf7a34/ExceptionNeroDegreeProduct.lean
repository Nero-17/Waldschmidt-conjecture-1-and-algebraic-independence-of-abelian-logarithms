import Q484.Crystal.ExceptionFourEven

namespace Q484.Crystal
variable {R I : Type*} [CommRing R]

theorem exceptionNeroDegreeMul (K : Type*) [Field K] [Algebra K R]
    (P : Set R) {m n : ℕ} {x y : R}
    (hx : x ∈ Submodule.span K (exceptionFourWords P {1} m))
    (hy : y ∈ Submodule.span K (exceptionFourWords P {1} n)) :
    x * y ∈ Submodule.span K (exceptionFourWords P {1} (m + n)) := by
  have join (a b : R) (ha : a ∈ exceptionFourWords P {1} m)
      (hb : b ∈ exceptionFourWords P {1} n) :
      a * b ∈ exceptionFourWords P {1} (m + n) := by
    clear hx
    induction m generalizing a with
    | zero =>
      have he : a = 1 := ha
      simpa [he] using hb
    | succ m ih =>
      rw [exceptionFourWords] at ha
      obtain ⟨u,hu,v,hv,rfl⟩ := ha
      rw [Nat.succ_add, exceptionFourWords, mul_assoc]
      exact ⟨u,hu,v*b,ih v hv,rfl⟩
  have incl : Set.image2 (· * ·) (exceptionFourWords P {1} m)
      (exceptionFourWords P {1} n) ⊆ exceptionFourWords P {1} (m+n) := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact join a b ha hb
  exact (Submodule.span_mono incl) (exceptionFourSpanMul K hx hy)
theorem exceptionNeroDegreeProduct (K : Type*) [Field K] [Algebra K R]
    (P : Set R) (s : Finset I) (d : I → ℕ) (f : I → R)
    (h : ∀ i ∈ s, f i ∈ Submodule.span K (exceptionFourWords P {1} (d i))) :
    (∏ i ∈ s, f i) ∈ Submodule.span K (exceptionFourWords P {1} (∑ i ∈ s, d i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, exceptionFourWords]
    exact Submodule.subset_span (Set.mem_singleton _)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact exceptionNeroDegreeMul K P (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

#print axioms exceptionNeroDegreeProduct
end Q484.Crystal


