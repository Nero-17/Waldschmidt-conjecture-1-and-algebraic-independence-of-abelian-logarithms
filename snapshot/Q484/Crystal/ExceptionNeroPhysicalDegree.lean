import Q484.Crystal.ExceptionNeroDropDirections
import Q484.Crystal.ExceptionNeroPeterUnits

namespace Q484.Crystal
open scoped Matrix
variable {K : Type} [Field K]
noncomputable section

def neroPhysicalH (p q : Fin 4 → K × K) (r s : Fin 4 → Fin 5 → K)
    {m J : ℕ} (d : Fin m → Fin 4) (v : Fin m → Fin 4 → Fin 2 → K)
    (a : Fin J → Fin 2) (g : NeroSL K) : Fin (m+J) → Fin 2 → K :=
  Fin.append (fun i => ![fourPolarRead p q (r (d i)) (fun k => g.val.mulVec (v i k)),
    fourPolarRead p q (s (d i)) (fun k => g.val.mulVec (v i k))])
    (fun i => Pi.single (a i) 1)

def neroPhysicalP {m : ℕ} (w : Fin m → Fin 2 → K) (e : Fin m → Fin 2)
    (g : NeroSL K) : K := ∏ k, g.val.mulVec (w k) (e k)

theorem exceptionNeroPhysicalDegree [CharZero K] (p q : Fin 4 → K × K)
    (h : (exceptionFourMatrix p q).det ≠ 0) :
    ∃ r s : Fin 4 → Fin 5 → K,
      (∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead p q (r d) (fun _ => u) =
        u 0 ^ d.val * u 1 ^ (3-d.val) * u 0) ∧
      (∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead p q (s d) (fun _ => u) =
        u 0 ^ d.val * u 1 ^ (3-d.val) * u 1) ∧
      ∀ (t J l : ℕ) (d : Fin (t-J) → Fin 4)
        (v : Fin (t-J) → Fin 4 → Fin 2 → K) (a : Fin J → Fin 2)
        (w : Fin (l-4*(t-J)) → Fin 2 → K) (e : Fin (l-4*(t-J)) → Fin 2)
        (b : Fin ((t-J)+J) → Fin 2),
        (fun g : NeroSL K => (∏ k, (g.val⁻¹).mulVec (neroPhysicalH p q r s d v a g k)
          (b k)) * neroPhysicalP w e g) ∈
          Submodule.span K (exceptionFourWords (neroDropLinear K) {1}
            (3*(t-J)+(l-4*(t-J))+J)) := by
  obtain ⟨r,s,hr,hs,hd⟩ := exceptionNeroDropDirections p q h
  refine ⟨r,s,hr,hs,?_⟩
  intro t J l d v a w e b
  have mem := hd t J l d v (fun i => b (Fin.castAdd J i))
    (fun i => b (Fin.natAdd (t-J) i)) a w e
  convert mem using 1
  funext g
  rw [Fin.prod_univ_add]
  simp [neroPhysicalH,neroPhysicalP,neroDropRead,Finset.prod_apply,Matrix.mulVec_single_one]
  <;> ring

#print axioms exceptionNeroPhysicalDegree
end
end Q484.Crystal
