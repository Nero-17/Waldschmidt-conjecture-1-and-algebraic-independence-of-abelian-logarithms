import Q484.Crystal.ExceptionFourCayley
import Q484.Crystal.ExceptionFourCayleyOpen
namespace Q484.Crystal
open Q484.CrystalFull MvPolynomial
variable {σ K : Type} [Field K] [CharZero K]
noncomputable section

def fourCayleyFrames (s : K) (z : σ × Fin 3 → K) : σ → Frame K :=
  fun i => fourCayley s (fun j => z (i,j))

def fourCayleyValid (z : σ × Fin 3 → K) : Prop :=
  ∀ i, fourCayleyDen (fun j => z (i,j)) ≠ 0

theorem fourCayleyClear (s : K) (P : MvPolynomial (Slots σ) K) :
    ∃ q d : MvPolynomial (σ × Fin 3) K,
      ∀ z : σ × Fin 3 → K, fourCayleyValid z →
        aeval z q = aeval (entries (fourCayleyFrames s z)) P * aeval z d ∧
        aeval z d ≠ 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c,1,by intros; simp⟩
  | add p r hp hr =>
    obtain ⟨q,d,hq⟩ := hp
    obtain ⟨t,e,ht⟩ := hr
    refine ⟨q*e+t*d,d*e,fun z hz => ?_⟩
    obtain ⟨a,b⟩ := hq z hz
    obtain ⟨c,f⟩ := ht z hz
    simp only [map_add,map_mul,a,c]
    exact ⟨by ring,mul_ne_zero b f⟩
  | mul_X p i hp =>
    obtain ⟨q,d,hq⟩ := hp
    rcases i with ⟨i,j,l⟩
    let u : Fin 3 → MvPolynomial (σ × Fin 3) K := fun a => X (i,a)
    refine ⟨q * fourCayleyNum (C s) u j l,d * fourCayleyDen u,fun z hz => ?_⟩
    have num : aeval z (fourCayleyNum (C s) u j l) =
        fourCayleyNum s (fun a => z (i,a)) j l := by
      fin_cases j <;> fin_cases l <;> simp [fourCayleyNum,fourCayleyDen,u]
    have den : aeval z (fourCayleyDen u) = fourCayleyDen (fun a => z (i,a)) := by
      simp [fourCayleyDen,u]
    simp only [map_mul,(hq z hz).1,num,den,aeval_X]
    refine ⟨?_,mul_ne_zero (hq z hz).2 (hz i)⟩
    simp only [entries,fourCayleyFrames,fourCayley,Matrix.of_apply]
    have h := hz i
    field_simp

theorem exceptionFourCayleyDense [Fintype σ] (s : K) (hs : s^2 = -3)
    (P : MvPolynomial (Slots σ) K) (B : σ → Frame K)
    (det : ∀ i, (B i).det = 1) (hp : aeval (entries B) P ≠ 0)
    (N : ℕ) (hn : 0 < N) :
    ∃ z : σ × Fin 3 → ℤ,
      let x := fun i => (N : K) * (z i : K)
      fourCayleyValid x ∧ (∀ i, (fourCayleyFrames s x i).det = 1) ∧
        aeval (entries (fourCayleyFrames s x)) P ≠ 0 := by
  classical
  obtain ⟨T,ht,ho,hnz⟩ := fourCayleyOpen P B det hp
  choose u hu he using fun i => fourCayley_inverse s hs (T i) (ht i) (ho i)
  let v : σ × Fin 3 → K := fun i => u i.1 i.2
  have eq : fourCayleyFrames s v = T := funext he
  obtain ⟨q,d,hq⟩ := fourCayleyClear s P
  have qn : q ≠ 0 := by
    intro h
    obtain ⟨a,b⟩ := hq v hu
    rw [h,map_zero,eq] at a
    exact (mul_ne_zero hnz b) a.symm
  let R : MvPolynomial (σ × Fin 3) K :=
    ∏ i : σ, fourCayleyDen (fun j => X (i,j))
  have ev (x : σ × Fin 3 → K) : aeval x R = ∏ i, fourCayleyDen (fun j => x (i,j)) := by
    simp [R,fourCayleyDen]
  have rn : R ≠ 0 := by
    intro h
    have g := ev v
    rw [h,map_zero] at g
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => hu i) g.symm
  obtain ⟨z,hz⟩ := fourCayleyGrid N hn (q*R) (mul_ne_zero qn rn)
  let x := fun i => (N : K) * (z i : K)
  change aeval x (q*R) ≠ 0 at hz
  rw [map_mul,ev] at hz
  have hx : fourCayleyValid x := fun i =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) i (Finset.mem_univ _)
  refine ⟨z,hx,fun i => fourCayley_det s hs _ (hx i),?_⟩
  have h := left_ne_zero_of_mul hz
  rw [(hq x hx).1] at h
  exact left_ne_zero_of_mul h

#print axioms fourCayleyClear
#print axioms exceptionFourCayleyDense
end
end Q484.Crystal
