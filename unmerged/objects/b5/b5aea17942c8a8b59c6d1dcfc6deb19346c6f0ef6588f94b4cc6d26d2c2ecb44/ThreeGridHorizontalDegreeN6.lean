import Q484.CrystalFull.JetHeightMany
namespace Q484.CrystalFull
open MvPolynomial
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency true
variable {ι σ F : Type*} [Field F]
local notation "P" => MvPolynomial (JetManyCoordinates ι σ) F
private inductive TriBound : MvPolynomial (JetManyCoordinates ι σ) F → ℕ → Prop where
  | const (a : F) : TriBound (C a) 0
  | var (i : ι × Fin 3) : TriBound (X (.inl i)) 1
  | aux (i : Option σ) : TriBound (X (.inr i)) 0
  | add {p q : P} {d : ℕ} : TriBound p d → TriBound q d → TriBound (p+q) d
  | mul {p q : P} {d e : ℕ} : TriBound p d → TriBound q e → TriBound (p*q) (d+e)
  | inc {p : P} {d e : ℕ} : TriBound p d → d ≤ e → TriBound p e

private theorem triOne : TriBound (1 : P) 0 := by simpa only [map_ofNat,map_one] using (TriBound.const (ι:=ι) (σ:=σ) (1:F))
private theorem triSub {p q : P} {d : ℕ} (hp : TriBound p d) (hq : TriBound q d) :
    TriBound (p-q) d := by
  simpa [sub_eq_add_neg] using hp.add (show TriBound (-q) d from by
    simpa using (TriBound.const (-1:F)).mul hq)

private theorem triBase (s : σ) (p : MvPolynomial Bool F) :
    TriBound (rename (jetManySlot (ι:=ι) s) (rename Sum.inr p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [rename_C]; exact .const _
  | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,rename_X,rename_X]
    cases i <;> exact hp.mul (.aux _)

variable [Fintype ι] [Fintype σ] [CharZero F] (c : ι → σ) (A B : σ → Polynomial F)
private theorem triFormula (s : σ) (i : ι) (j : Fin 3) (α β γ δ ε : MvPolynomial Bool F) :
    TriBound (rename (jetManySlot s) (horizontalField α β γ δ ε (.inl (i,j)))) 3 := by
  have two : TriBound (2 : P) 0 := by simpa only [map_ofNat,map_one] using (TriBound.const (ι:=ι) (σ:=σ) (2:F))
  have three : TriBound (3 : P) 0 := by simpa only [map_ofNat,map_one] using (TriBound.const (ι:=ι) (σ:=σ) (3:F))
  have six : TriBound (6 : P) 0 := by simpa only [map_ofNat,map_one] using (TriBound.const (ι:=ι) (σ:=σ) (6:F))
  have v (t : Fin 3) : TriBound (X (.inl (i,t)) : P) 1 := .var _
  have b := triBase (ι:=ι) s β
  have a := triBase (ι:=ι) s α
  fin_cases j <;> simp only [horizontalField,map_add,map_sub,map_mul,map_ofNat,rename_X,
    jetManySlot,pow_two,rename_C]
  · exact ((triSub (triSub ((b.mul (v 1)).mul (v 2))
      ((two.mul b).mul ((v 0).mul (v 0)))) (((two.mul a).mul (v 0)).inc (by decide))).add
      ((triBase (ι:=ι) s δ).inc (by decide))).inc (by decide)
  · exact triSub ((b.mul (triSub (six.mul ((v 0).mul (v 0))) ((triBase (ι:=ι) s γ).inc (by decide)))).mul (v 2))
      (((((three.mul a).inc (show 0 ≤ 1 by decide)).add ((three.mul b).mul (v 0))).mul (v 1)).inc (by decide))
  · exact (triSub ((triSub (b.mul (v 0)) (a.inc (by decide))).mul (v 2))
      (((b.mul (v 1)).mul (.const _)).inc (by decide))).inc (by decide)

private theorem triRate (i : ι) (j : Fin 3) :
    TriBound (jetManyField c A B (X (.inl (i,j)))) 3 := by
  rw [jetManyField,polynomialField_X]
  change TriBound (rename (jetManySlot (c i)) (jetStandardField ι (A (c i)) (B (c i)) (X (.inl (i,j))))) 3
  rw [jetStandardField,polynomialField_X]
  exact triFormula _ _ _ _ _ _ _ _

private theorem triStep {p : P} {d : ℕ} (hp : TriBound p d) :
    TriBound (jetManyField c A B p) (d+2) := by
  induction hp with
  | const a =>
    have h : jetManyField c A B (C a) = 0 := (jetManyField c A B).map_algebraMap a
    rw [h]
    simpa using (TriBound.const (ι:=ι) (σ:=σ) (0:F)).inc (show 0 ≤ 0+2 by decide)
  | var i => exact triRate c A B i.1 i.2
  | aux i =>
    rw [jetManyField,polynomialField_X]
    cases i with
    | none => exact triOne.inc (by decide)
    | some s =>
      change TriBound (rename (jetManySlot s) (jetStandardField ι (A s) (B s) (X (.inr true)))) 2
      rw [jetStandardField,polynomialField_X]
      exact (triBase _ _).inc (by decide)
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | mul h k ih ik =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact ((h.mul ik).inc (by omega)).add ((k.mul ih).inc (by omega))
  | inc _ h ih => exact ih.inc (by omega)

private theorem triStart (f : MvPolynomial (ι × Fin 3) F) :
    TriBound (rename (Sum.inl : ι × Fin 3 → JetManyCoordinates ι σ) f) f.totalDegree := by
  classical
  have hp (i : ι × Fin 3) (n : ℕ) : TriBound (X (.inl i) ^ n : P) n := by
    induction n with
    | zero => simpa using (triOne (ι:=ι) (σ:=σ) (F:=F))
    | succ n ih => rw [pow_succ]; exact ih.mul (.var _)
  have prod (m : (ι × Fin 3) →₀ ℕ) (s : Finset (ι × Fin 3)) :
      TriBound (∏ i ∈ s, (X (.inl i) : P) ^ m i) (∑ i ∈ s, m i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (triOne (ι:=ι) (σ:=σ) (F:=F))
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact (hp _ _).mul ih
  have hid : (rename (Sum.inl : ι × Fin 3 → JetManyCoordinates ι σ) (R:=F)).toRingHom =
      eval₂Hom C (fun i => X (.inl i)) := by
    apply ringHom_ext <;> intro i <;> simp
  change TriBound ((rename _).toRingHom f) _
  have term (m : (ι × Fin 3) →₀ ℕ) (hm : m ∈ f.support) :
      TriBound (eval₂Hom (C : F →+* P) (fun i => X (.inl i)) (monomial m (f.coeff m))) f.totalDegree := by
    rw [eval₂Hom_monomial]
    exact ((TriBound.const _).mul (prod m m.support)).inc (by rw [zero_add]; exact le_totalDegree hm)
  rw [hid]
  conv => arg 1; rw [f.as_sum,map_sum]
  generalize f.support = s at term ⊢
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    simpa using (TriBound.const (ι:=ι) (σ:=σ) (0:F)).inc (Nat.zero_le f.totalDegree)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (term i (by simp)).add (ih (fun m hm => term m (by simp [hm])))

private theorem triEval (w : σ → F) {p : P} {d : ℕ} (hp : TriBound p d) :
    (aeval (jetManyVars w) p).totalDegree ≤ d := by
  induction hp with
  | const a => simp
  | var i => simp [jetManyVars]
  | aux i => cases i <;> simp [jetManyVars]
  | add _ _ ih ik => rw [map_add]; exact (totalDegree_add _ _).trans (max_le ih ik)
  | mul _ _ ih ik => rw [map_mul]; exact (totalDegree_mul _ _).trans (Nat.add_le_add ih ik)
  | inc _ h ih => exact ih.trans h

theorem jetManyTransport_exact_degreeN6 (f : MvPolynomial (ι × Fin 3) F) (u : F) (H : ℕ) :
    (jetManyTransport c A B f u H).totalDegree ≤ f.totalDegree + 2*H := by
  have step (n : ℕ) : TriBound ((jetManyField c A B)^[n] (rename Sum.inl f)) (f.totalDegree+2*n) := by
    induction n with
    | zero => simpa using (triStart (σ:=σ) f)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (triStep c A B ih).inc (by omega)
  rw [jetManyTransport,transportPolynomial,map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun n hn => ?_)
  rw [map_mul,aeval_C]
  apply (totalDegree_mul _ _).trans
  change (C (u^n / (n.factorial : F)) : MvPolynomial (ι × Fin 3) F).totalDegree + _ ≤ _
  rw [totalDegree_C,zero_add]
  exact (triEval _ (step n)).trans (by have := Finset.mem_range.mp hn; omega)

#print axioms jetManyTransport_exact_degreeN6
end
end Q484.CrystalFull


