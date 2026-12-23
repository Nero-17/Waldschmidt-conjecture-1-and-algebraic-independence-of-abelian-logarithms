import Q484.MixedSlots.ThreeGridHorizontalDegreeN6

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth
variable {F ι : Type*} [Field F] [CharZero F] [Fintype ι]

private theorem n22SlotTransport {I J : Type*} (r : I → J)
    (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (E : Derivation F (MvPolynomial J F) (MvPolynomial J F))
    (h : ∀ i, rename r (D (X i)) = E (X (r i)))
    (P : MvPolynomial I F) (u : F) (H : ℕ) :
    rename r (transportPolynomial D P u H) =
      transportPolynomial E (rename r P) u H := by
  have step (p : MvPolynomial I F) : rename r (D p) = E (rename r p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hd : D (C a) = 0 := D.map_algebraMap a
      have he : E (C a) = 0 := E.map_algebraMap a
      rw [hd, map_zero, rename_C, he]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add, rename_X, hp, h]
  have iter (n : ℕ) : rename r (D^[n] P) = E^[n] (rename r P) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, ih]
  simp only [transportPolynomial, map_sum, map_mul, rename_C, iter]

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

private theorem n22BaseGenerator (A B : Polynomial F) :
    jetStandardField ι A B (X (.inr false)) = 1 := by
  rw [jetStandardField, polynomialField_X]
  rfl

private theorem n22SingleGenerators (A B : Polynomial F) (i : HorizontalCoordinates ι) :
    rename (jetManySlot ()) (jetStandardField ι A B (X i)) =
      jetManyField (fun _ : ι => ()) (fun _ => A) (fun _ => B) (X (jetManySlot () i)) := by
  rw [jetManyField, polynomialField_X]
  rcases i with a | b
  · rfl
  · cases b
    · rw [n22BaseGenerator, map_one] <;> rfl
    · rfl

private theorem n22SingleEvaluation (w : F) (P : MvPolynomial (HorizontalCoordinates ι) F) :
    jetSpecialize w P =
      aeval (jetManyVars (ι := ι) (fun _ : Unit => w)) (rename (jetManySlot ()) P) := by
  have h : jetSpecialize (ι := ι) w =
      (aeval (jetManyVars (ι := ι) (fun _ : Unit => w))).comp (rename (jetManySlot ())) := by
    ext i
    rcases i with a | b
    · simp only [jetSpecialize, aeval_X, jetSpecializeVars, AlgHom.comp_apply,
        rename_X, jetManySlot, jetManyVars]
    · cases b <;> simp only [jetSpecialize, aeval_X, jetSpecializeVars,
        AlgHom.comp_apply, rename_X, jetManySlot, jetManyVars]
  exact DFunLike.congr_fun h P

private theorem n22SingleRename (f : MvPolynomial (ι × Fin 3) F) :
    rename (jetManySlot ()) (rename (Sum.inl : ι × Fin 3 → HorizontalCoordinates ι) f) =
      rename (Sum.inl : ι × Fin 3 → JetManyCoordinates ι Unit) f := by
  rw [rename_rename] <;> rfl

theorem n22StandardTransport_eq_single (A B : Polynomial F)
    (f : MvPolynomial (ι × Fin 3) F) (u : F) (H : ℕ) :
    jetStandardTransport A B f u H =
      jetManyTransport (fun _ : ι => ()) (fun _ => A) (fun _ => B) f u H := by
  have h := n22SlotTransport (jetManySlot ()) (jetStandardField ι A B)
    (jetManyField (fun _ : ι => ()) (fun _ => A) (fun _ => B))
    (n22SingleGenerators A B) (rename Sum.inl f) u H
  rw [n22SingleRename] at h
  unfold jetStandardTransport centralTransport jetManyTransport
  rw [n22SingleEvaluation, h]

theorem n22StandardTransportDegree (A B : Polynomial F)
    (f : MvPolynomial (ι × Fin 3) F) (u : F) (H : ℕ) :
    (jetStandardTransport A B f u H).totalDegree ≤ f.totalDegree + 2*H := by
  rw [n22StandardTransport_eq_single]
  exact jetManyTransport_exact_degreeN6 (fun _ : ι => ()) (fun _ => A) (fun _ => B) f u H

#print axioms n22StandardTransportDegree
end Q484.CrystalFull
