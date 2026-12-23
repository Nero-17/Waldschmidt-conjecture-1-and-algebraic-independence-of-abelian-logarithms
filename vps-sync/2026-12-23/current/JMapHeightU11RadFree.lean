import Mathlib
open Polynomial Module
namespace Q484.Mixed
set_option maxHeartbeats 1600000 in
theorem u11RadFree {R : Type} [CommRing R] [Nontrivial R] (N : ℕ) (hN : 0 < N)
    (t : ℕ) (a : Fin t → Rˣ) :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra R B),
    Nonempty (Basis (Fin (N^t)) R B) ∧ ∃ x : Fin t → B,
      (∀ i, x i ^ N = algebraMap R B (a i : R)) ∧
      ∀ (S : Type) [CommRing S] (σ : R →+* S) (y : Fin t → S),
        (∀ i, y i ^ N = σ (a i : R)) →
        ∃! φ : B →+* S, (∀ z, φ (algebraMap R B z) = σ z) ∧ ∀ i, φ (x i) = y i := by
  classical
  induction t with
  | zero =>
    refine ⟨R, inferInstance, inferInstance, Algebra.id R, ?_, Fin.elim0,
      (fun i => Fin.elim0 i), ?_⟩
    · rw [pow_zero]
      exact ⟨Basis.singleton (Fin 1) R⟩
    · intro S _ σ y _
      exact ⟨σ, ⟨fun _ => rfl, fun i => Fin.elim0 i⟩, fun ψ hψ => RingHom.ext hψ.1⟩
  | succ t ih =>
    obtain ⟨B, hB, hnB, hAB, ⟨b⟩, x, hx, universal⟩ := ih (fun i => a i.succ)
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
    · let e : Fin (N^t) × Fin f.natDegree ≃ Fin (N^(t+1)) :=
        Fintype.equivOfCardEq (by simp [hdeg, pow_succ])
      exact ⟨(b.smulTower (AdjoinRoot.powerBasisAux' hm)).reindex e⟩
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

#print axioms u11RadFree
end Q484.Mixed
