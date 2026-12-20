import Q484.Crystal.ExceptionNeroReverseColumn
import Q484.Crystal.ExceptionNeroPhysicalDegree
namespace Q484.Crystal
variable {K : Type} [Field K]

theorem exceptionNeroFreeCore (P Q : Fin 4 → K × K) (R U : Fin 4 → Fin 5 → K)
    {h J p q : ℕ} (hpq : p+q=J) (D : Fin h → Fin 4) (z : K) :
    ∃ a : Fin J → Fin 2, ∀ (g : NeroSL K) (ℓ : (Fin 2 → K) →ₗ[K] K),
      let A := ℓ ![1,0]
      let B := ℓ ![0,1]
      let u := ![g.val 0 0 + z*g.val 0 1, g.val 1 0 + z*g.val 1 1]
      (∏ j, ℓ (neroPhysicalH P Q R U D (fun _ _ => ![1,z]) a g j)) =
        A^p * B^q * (∏ r : Fin h, (A * fourPolarRead P Q (R (D r)) (fun _ => u) +
          B * fourPolarRead P Q (U (D r)) (fun _ => u))) := by
  subst J
  let a : Fin (p+q) → Fin 2 := Fin.append (fun _ : Fin p => 0) (fun _ : Fin q => 1)
  refine ⟨a, ?_⟩
  intro g ℓ A B u
  have coords (v : Fin 2 → K) : ℓ v = A * v 0 + B * v 1 := by
    by_cases hK : CharZero K
    · letI := hK
      exact exceptionNeroColumnCoordinates ℓ v
    · have e : v = v 0 • ![(1:K),0] + v 1 • ![(0:K),1] := by
        funext k
        fin_cases k <;> simp
      exact (congrArg ℓ e).trans (by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        dsimp [A,B]
        ring)
  have gv : g.val.mulVec ![1,z] = u := by
    funext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,u,mul_comm]
  have free : (∏ i, ℓ (Pi.single (a i) (1:K))) = A^p * B^q := by
    have e₀ : (Pi.single (0:Fin 2) (1:K)) = ![1,0] := by
      funext k
      fin_cases k <;> simp
    have e₁ : (Pi.single (1:Fin 2) (1:K)) = ![0,1] := by
      funext k
      fin_cases k <;> simp
    rw [Fin.prod_univ_add]
    simp [a,e₀,e₁,A,B]
  have core (r : Fin h) :
      ℓ ![fourPolarRead P Q (R (D r)) (fun _ => u),fourPolarRead P Q (U (D r)) (fun _ => u)] =
      A * fourPolarRead P Q (R (D r)) (fun _ => u) +
      B * fourPolarRead P Q (U (D r)) (fun _ => u) := by
    rw [coords]
    rfl
  rw [Fin.prod_univ_add, mul_comm]
  simp [neroPhysicalH, gv, free, core]

#print axioms exceptionNeroFreeCore
end Q484.Crystal
