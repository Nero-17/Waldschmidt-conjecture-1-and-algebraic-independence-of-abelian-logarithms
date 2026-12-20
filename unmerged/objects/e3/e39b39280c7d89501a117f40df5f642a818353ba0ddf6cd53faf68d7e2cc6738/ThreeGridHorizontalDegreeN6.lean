import Q484.CrystalFull.JetHeightMany
namespace Q484.CrystalFull
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1800000
variable {ι σ F : Type*} [Field F]
local notation "P" => MvPolynomial (JetManyCoordinates ι σ) F
private inductive TriBound : MvPolynomial (JetManyCoordinates ι σ) F → ℕ → Prop where
  | const (a : F) : TriBound (C a) 0
  | var (i : ι × Fin 3) : TriBound (X (.inl i)) 1
  | aux (i : Option σ) : TriBound (X (.inr i)) 0
  | add {p q : P} {d : ℕ} : TriBound p d → TriBound q d → TriBound (p+q) d
  | mul {p q : P} {d e : ℕ} : TriBound p d → TriBound q e → TriBound (p*q) (d+e)
  | inc {p : P} {d e : ℕ} : TriBound p d → d ≤ e → TriBound p e

private theorem triOne : TriBound (1 : P) 0 := by simpa using (TriBound.const (ι:=ι) (σ:=σ) (1:F))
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
private theorem triRate (i : ι) (j : Fin 3) :
    TriBound (jetManyField c A B (X (.inl (i,j)))) 3 := by
  have two : TriBound (2 : P) 0 := by simpa using (TriBound.const (ι:=ι) (σ:=σ) (2:F))
  have three : TriBound (3 : P) 0 := by simpa using (TriBound.const (ι:=ι) (σ:=σ) (3:F))
  have six : TriBound (6 : P) 0 := by simpa using (TriBound.const (ι:=ι) (σ:=σ) (6:F))
  have v (t : Fin 3) : TriBound (X (.inl (i,t)) : P) 1 := .var _
  have b := triBase (ι:=ι) (c i) (baseBeta (A (c i)) (B (c i)))
  have a := triBase (ι:=ι) (c i) (baseAlpha (A (c i)) (B (c i)))
  rw [jetManyField,polynomialField_X]
  change TriBound (rename (jetManySlot (c i)) (jetStandardField ι (A (c i)) (B (c i)) (X (.inl (i,j))))) 3
  rw [jetStandardField,polynomialField_X]
  fin_cases j <;> simp only [horizontalField,map_add,map_sub,map_mul,map_ofNat,rename_X,
    jetManySlot,pow_two,rename_C]
  · exact ((triSub (triSub ((b.mul (v 1)).mul (v 2))
      ((two.mul b).mul ((v 0).mul (v 0)))) (((two.mul a).mul (v 0)).inc (by decide))).add
      ((triBase _ _).inc (by decide))).inc (by decide)
  · exact triSub ((b.mul (triSub (six.mul ((v 0).mul (v 0))) ((triBase _ _).inc (by decide)))).mul (v 2))
      (((((three.mul a).inc (show 0 ≤ 1 by decide)).add ((three.mul b).mul (v 0))).mul (v 1)).inc (by decide))
  · exact (triSub ((triSub (b.mul (v 0)) (a.inc (by decide))).mul (v 2))
      (((b.mul (v 1)).mul (.const _)).inc (by decide))).inc (by decide)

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

end
end Q484.CrystalFull
