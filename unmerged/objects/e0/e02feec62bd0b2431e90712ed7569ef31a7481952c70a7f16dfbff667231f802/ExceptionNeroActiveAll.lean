import Q484.Crystal.ExceptionNeroModeSpace
import Q484.Crystal.ExceptionNeroOrderedActive
import Q484.Crystal.ExceptionNeroOrderedPad

namespace Q484.Crystal
noncomputable section

theorem exceptionNeroTailAll (P Q : Fin 4 → ℂ × ℂ) (i : Fin 4) (e : ℕ) (he : e=0 ∨ e=2)
    (a b : Fin 2 → ℂ) :
    let p := P i
    let q := Q i
    ∃ (φ : ((Fin e → Fin 2) → ℂ) →ₗ[ℂ] ℂ) (v : Fin e → Fin 2 → ℂ),
    φ ∈ neroModeSpace P Q (fun _ => i) ∧
    (∀ g : NeroSL ℂ, φ (fun r => ∏ j, g.val.mulVec (v j) (r j)) =
      if e = 0 then 1 else
        exceptionFourLinear (g.val.mulVec a 0) (g.val.mulVec a 1) p *
        exceptionFourLinear (g.val.mulVec b 0) (g.val.mulVec b 1) q) ∧
    ∀ x : Fin e → Fin 2 → ℂ, ∃ y z : Fin 2 → ℂ, ∀ g : NeroSL ℂ,
      φ (fun r => ∏ j, g.val.mulVec (x j) (r j)) = if e=0 then 1 else
        exceptionFourLinear (g.val.mulVec y 0) (g.val.mulVec y 1) p *
        exceptionFourLinear (g.val.mulVec z 0) (g.val.mulVec z 1) q := by
  intro p q
  rcases he with rfl | rfl
  · refine ⟨neroTensorRow 0,0,?_,?_,?_⟩
    · apply Submodule.subset_span
      refine ⟨⟨0,by simp⟩,?_⟩
      apply congrArg neroTensorRow
      exact funext fun j => Fin.elim0 j
    intro g
    rw [neroTensorRow_apply]
    simp
    intro x
    exact ⟨0,0,fun g => by rw [neroTensorRow_apply]; simp⟩
  · refine ⟨neroTensorRow ![![p.1,p.2],![q.1,q.2]],![a,b],exceptionNeroModeTail P Q i,?_,?_⟩
    intro g
    rw [neroTensorRow_apply]
    simp [Fin.prod_univ_two,Fin.sum_univ_two,exceptionFourLinear]

    intro x
    refine ⟨x 0,x 1,?_⟩
    intro g
    rw [neroTensorRow_apply]
    simp [Fin.prod_univ_two,Fin.sum_univ_two,exceptionFourLinear]

def neroActiveTag {h k : ℕ} (e : ℕ) (i : Fin 4) :
    ∀ j, Fin (neroActiveSize (h:=h) (k:=k) e j) → Fin 4
  | .inl _ => id
  | .inr _ => fun _ => i

theorem exceptionNeroActiveAll {Ω : Type} (p q : Fin 4 → ℂ × ℂ)
    (R U : Fin 4 → Fin 5 → ℂ) {h k J : ℕ}
    (d : Fin h → Fin 4) (v : Fin h → Fin 4 → Fin 2 → ℂ)
    (a : Fin J → Fin 2) (ℓ : Ω → (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    (C : Fin k → Fin 5 → ℂ) (e : ℕ) (he : e=0 ∨ e=2) (i : Fin 3)
    (V : Fin k → Fin 4 → Fin 2 → ℂ) (b b' : Fin 2 → ℂ) :
    let m := neroActiveSize (h:=h) (k:=k) e
    ∃ (φ : Ω → ∀ j, ((Fin (m j) → Fin 2) → ℂ) →ₗ[ℂ] ℂ)
      (u : ∀ j, Fin (m j) → Fin 2 → ℂ),
    (∀ ω j, φ ω j ∈ neroModeSpace p q (neroActiveTag e (neroQuadraticIndex i) j)) ∧
    (∀ ω g, (∏ j, ℓ ω (neroPhysicalH p q R U d v a g j)) *
      neroFreeFill p q C e i V b b' g =
      (∏ j, ℓ ω (Pi.single (a j) 1)) * ∏ j, φ ω j
        (fun r => ∏ l, g.val.mulVec (u j l) (r l))) ∧
    ∀ (x : ∀ j, Fin (m j) → Fin 2 → ℂ), ∃ (v' : Fin h → Fin 4 → Fin 2 → ℂ) (V' : Fin k → Fin 4 → Fin 2 → ℂ) (y z : Fin 2 → ℂ),
      ∀ ω g, (∏ j, ℓ ω (neroPhysicalH p q R U d v' a g j)) * neroFreeFill p q C e i V' y z g =
        (∏ j, ℓ ω (Pi.single (a j) 1)) * ∏ j, φ ω j (fun r => ∏ l, g.val.mulVec (x j l) (r l)) := by
  intro m
  obtain ⟨ψ,y,hψ,tail,allTail⟩ := exceptionNeroTailAll p q (neroQuadraticIndex i) e he b b'
  let φ (ω : Ω) : ∀ j, ((Fin (m j) → Fin 2) → ℂ) →ₗ[ℂ] ℂ
    | .inl (.inl j) => neroPhysicalRow p q R U (d j) (ℓ ω)
    | .inl (.inr j) => neroFourRow p q (C j)
    | .inr _ => ψ
  let u : ∀ j, Fin (m j) → Fin 2 → ℂ
    | .inl (.inl j) => v j
    | .inl (.inr j) => V j
    | .inr _ => y
  refine ⟨φ,u,?_,?_,?_⟩
  · intro ω j
    rcases j with (j|j)|j
    · exact exceptionNeroModePhysical p q R U (d j) (ℓ ω)
    · exact exceptionNeroModeFour p q (C j)
    · exact hψ
  intro ω g
  rw [exceptionNeroOrderedH,neroFreeFill,← tail g,Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  simp only [Fintype.prod_unique]
  have hh : (∏ j, fourPolarRead p q (C j) (fun l => g.val.mulVec (V j l))) =
      ∏ j, neroFourRow p q (C j) (fun r => ∏ l, g.val.mulVec (V j l) (r l)) :=
    Finset.prod_congr rfl fun j _ => (exceptionNeroFourRow p q (C j)
      (fun l => g.val.mulVec (V j l))).symm
  rw [hh]
  dsimp only [φ,u]
  rw [mul_comm _ (∏ j, ℓ ω (Pi.single (a j) 1))]
  simp only [mul_assoc]
  <;> rfl

  intro x
  obtain ⟨z,z',hx⟩ := allTail (x (.inr ()))
  let v₀ : Fin h → Fin 4 → Fin 2 → ℂ := fun j => x (.inl (.inl j))
  let V₀ : Fin k → Fin 4 → Fin 2 → ℂ := fun j => x (.inl (.inr j))
  refine ⟨v₀,V₀,z,z',?_⟩
  intro ω g
  rw [exceptionNeroOrderedH,neroFreeFill,← hx g,Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  simp only [Fintype.prod_unique]
  have hh : (∏ j, fourPolarRead p q (C j) (fun l => g.val.mulVec (V₀ j l))) =
      ∏ j, neroFourRow p q (C j) (fun r => ∏ l, g.val.mulVec (V₀ j l) (r l)) :=
    Finset.prod_congr rfl fun j _ => (exceptionNeroFourRow p q (C j)
      (fun l => g.val.mulVec (V₀ j l))).symm
  rw [hh]
  dsimp only [φ]
  rw [mul_comm _ (∏ j, ℓ ω (Pi.single (a j) 1))]
  simp only [mul_assoc]
  <;> rfl

#print axioms exceptionNeroActiveAll
end
end Q484.Crystal







