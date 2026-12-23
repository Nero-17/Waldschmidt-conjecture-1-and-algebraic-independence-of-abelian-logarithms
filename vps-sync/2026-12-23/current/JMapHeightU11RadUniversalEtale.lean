import Mathlib
open Polynomial Module
namespace Q484.Mixed
set_option maxHeartbeats 1600000 in
private theorem u11_etale_model {R : Type} [CommRing R] [Nontrivial R] (N : ℕ) (hN : 0 < N)
    (huN : IsUnit (N : R))
    (step : ∀ (S : Type) [CommRing S], IsUnit (N : S) → ∀ a : S, IsUnit a →
      Algebra.Etale S (AdjoinRoot (X ^ N - C a)))
    (t : ℕ) (a : Fin t → Rˣ) :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra R B),
    Algebra.Etale R B ∧ ∃ x : Fin t → B,
      (∀ i, x i ^ N = algebraMap R B (a i : R)) ∧
      ∀ (S : Type) [CommRing S] (σ : R →+* S) (y : Fin t → S),
        (∀ i, y i ^ N = σ (a i : R)) →
        ∃! φ : B →+* S, (∀ z, φ (algebraMap R B z) = σ z) ∧ ∀ i, φ (x i) = y i := by
  classical
  induction t with
  | zero =>
    refine ⟨R, inferInstance, inferInstance, Algebra.id R, ?_, Fin.elim0,
      (fun i => Fin.elim0 i), ?_⟩
    · infer_instance
    · intro S _ σ y _
      exact ⟨σ, ⟨fun _ => rfl, fun i => Fin.elim0 i⟩, fun ψ hψ => RingHom.ext hψ.1⟩
  | succ t ih =>
    obtain ⟨B, hB, hnB, hAB, etB, x, hx, universal⟩ := ih (fun i => a i.succ)
    let f : B[X] := X ^ N - C (algebraMap R B (a 0 : R))
    have hm : f.Monic := monic_X_pow_sub_C _ hN.ne'
    have hdeg : f.natDegree = N := natDegree_X_pow_sub_C _
    letI : Nontrivial (AdjoinRoot f) := (AdjoinRoot.nontrivial_iff_of_monic hm).mpr
      (by unfold f; rw [degree_X_pow_sub_C hN]; exact_mod_cast hN)
    let z : Fin (t+1) → AdjoinRoot f := Fin.cons (AdjoinRoot.root f)
      (fun i => AdjoinRoot.of f (x i))
    have tower (u : R) : algebraMap R (AdjoinRoot f) u =
        AdjoinRoot.of f (algebraMap R B u) := rfl
    refine ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, ?_, z, ?_, ?_⟩
    · have un : IsUnit (N : B) := by simpa using huN.map (algebraMap R B)
      letI : Algebra.Etale B (AdjoinRoot f) :=
        step B un _ ((a 0).isUnit.map (algebraMap R B))
      exact Algebra.Etale.comp R B (AdjoinRoot f)
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [tower]
        have h := AdjoinRoot.eval₂_root f
        change (X ^ N - C (algebraMap R B (a 0 : R))).eval₂
          (AdjoinRoot.of f) (AdjoinRoot.root f) = 0 at h
        rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
        exact h
      | succ i =>
        simp only [z, Fin.cons_succ, ← map_pow, hx, tower]
    · intro S _ σ y hy
      obtain ⟨φ,⟨hc,he⟩,hu⟩ := universal S σ (fun i => y i.succ) (fun i => hy i.succ)
      have hroot : f.eval₂ φ (y 0) = 0 := by
        unfold f
        rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hc, hy, sub_self]
      refine ⟨AdjoinRoot.lift φ (y 0) hroot, ⟨?_,?_⟩, ?_⟩
      · intro u
        rw [tower, AdjoinRoot.lift_of, hc]
      · intro i
        cases i using Fin.cases with
        | zero => exact AdjoinRoot.lift_root hroot
        | succ i => simp only [z, Fin.cons_succ, AdjoinRoot.lift_of, he]
      · rintro ψ ⟨hψ,hz⟩
        apply AdjoinRoot.ringHom_ext
        · rw [AdjoinRoot.lift_comp_of]
          apply hu
          refine ⟨?_, ?_⟩
          · intro u
            exact hψ u
          · intro j
            simpa only [z, Fin.cons_succ, RingHom.comp_apply] using (hz (Fin.succ j))
        · rw [AdjoinRoot.lift_root]
          exact hz 0

set_option maxHeartbeats 1600000 in
theorem u11RadUniversalEtale {R : Type} [CommRing R] [Nontrivial R]
    (N : ℕ) (hN : 0 < N) (huN : IsUnit (N : R))
    (step : ∀ (S : Type) [CommRing S], IsUnit (N : S) → ∀ a : S, IsUnit a →
      Algebra.Etale S (AdjoinRoot (X ^ N - C a)))
    (t : ℕ) (a : Fin t → Rˣ)
    (B : Type) [CommRing B] [Algebra R B] (x : Fin t → B)
    (hx : ∀ i, x i ^ N = algebraMap R B (a i : R))
    (univ : ∀ (S : Type) [CommRing S] (σ : R →+* S) (y : Fin t → S),
        (∀ i, y i ^ N = σ (a i : R)) →
        ∃! φ : B →+* S, (∀ z, φ (algebraMap R B z) = σ z) ∧ ∀ i, φ (x i) = y i) :
    Algebra.Etale R B := by
  obtain ⟨D,ringD,ntD,algD,etD,y,hy,model⟩ := u11_etale_model N hN huN step t a
  obtain ⟨f,⟨fc,fx⟩,_⟩ := model B (algebraMap R B) x hx
  obtain ⟨g,⟨gc,gy⟩,_⟩ := univ D (algebraMap R D) y hy
  have left : g.comp f = RingHom.id D := by
    apply (model D (algebraMap R D) y hy).unique
    · exact ⟨fun z => (congrArg g (fc z)).trans (gc z),
        fun i => (congrArg g (fx i)).trans (gy i)⟩
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
  have right : f.comp g = RingHom.id B := by
    apply (univ B (algebraMap R B) x hx).unique
    · exact ⟨fun z => (congrArg f (gc z)).trans (fc z),
        fun i => (congrArg f (gy i)).trans (fx i)⟩
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
  let e : D ≃ₐ[R] B :=
    { toFun := f
      invFun := g
      left_inv := fun z => DFunLike.congr_fun left z
      right_inv := fun z => DFunLike.congr_fun right z
      map_add' := map_add f
      map_mul' := map_mul f
      commutes' := fc }
  exact Algebra.Etale.of_equiv e

#print axioms u11RadUniversalEtale
end Q484.Mixed
