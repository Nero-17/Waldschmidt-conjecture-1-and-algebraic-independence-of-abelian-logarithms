import Q484.JointCrystal.Entry75Variables
namespace Q484.JointCrystal
open MvPolynomial
variable {F K ι : Type*} [Field F] [Field K] [Algebra F K]
set_option maxHeartbeats 900000

theorem entry75SumTranspose {M : Matrix (Fin 2) (Fin 2) K} {t d : F} {m : ι → K}
    (h : entry75SumStatement F M t d m) : entry75SumStatement F M.transpose t d m := by
  let f : (Fin 2 × Fin 2) ⊕ ι → (Fin 2 × Fin 2) ⊕ ι := Sum.map Prod.swap id
  let r : MvPolynomial ((Fin 2 × Fin 2) ⊕ ι) F →+* MvPolynomial ((Fin 2 × Fin 2) ⊕ ι) F :=
    (rename f).toRingHom
  have inv : r.comp r = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [r]
    · rintro (⟨i,j⟩ | a) <;> simp [r,f]
  have sur : Function.Surjective r := fun x => ⟨r x, DFunLike.congr_fun inv x⟩
  let ev (A : Matrix (Fin 2) (Fin 2) K) := (aeval
    (Sum.elim (fun ij : Fin 2 × Fin 2 => A ij.1 ij.2) m) :
    MvPolynomial ((Fin 2 × Fin 2) ⊕ ι) F →ₐ[F] K).toRingHom
  have he : (ev M.transpose).comp r = ev M := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [ev,r]
    · rintro (⟨i,j⟩ | a) <;> simp [ev,r,f]
  unfold entry75SumStatement at h ⊢
  refine (Ideal.map_comap_of_surjective r sur (RingHom.ker (ev M.transpose))).symm.trans ?_
  have hk : Ideal.comap r (RingHom.ker (ev M.transpose)) = RingHom.ker (ev M) :=
    congrArg RingHom.ker he
  rw [hk]
  refine (congrArg (Ideal.map r) h).trans ?_
  rw [Ideal.map_span]
  simp [r,f,mul_comm]

#print axioms entry75SumTranspose
end Q484.JointCrystal
