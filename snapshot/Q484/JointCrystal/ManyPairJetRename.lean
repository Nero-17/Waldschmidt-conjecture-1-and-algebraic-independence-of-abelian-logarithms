import Q484.HeightFull.MarkedProjection
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection MvPolynomial
noncomputable section
variable (ι : Type)
def manyPairJetRename (j : (Option ι × Fin 2) × Fin 3) :
    Unit × P (fun _ : Option ι × Fin 2 => Empty) :=
  let labels := fun _ : Option ι × Fin 2 => Empty
  ![w labels j.1,w' labels j.1,b labels j.1] j.2

theorem manyPairJetRename_injective : Function.Injective (manyPairJetRename ι) := by
  rintro ⟨i,r⟩ ⟨j,s⟩
  fin_cases r <;> fin_cases s <;> simp [manyPairJetRename,w,w',b]

variable {ι} {L F : Type} [Field L] [Field F]
    (f : MvPolynomial ((Option ι × Fin 2) × Fin 3) L)

theorem manyPairJetRename_degree :
    (rename (manyPairJetRename ι) f).totalDegree ≤ f.totalDegree :=
  totalDegree_rename_le _ _

theorem manyPairJetRename_coeff (m : ((Option ι × Fin 2) × Fin 3) →₀ ℕ) :
    (rename (manyPairJetRename ι) f).coeff (Finsupp.mapDomain (manyPairJetRename ι) m) = f.coeff m :=
  coeff_rename_mapDomain _ (manyPairJetRename_injective ι) _ _

theorem manyPairJetRename_coeff_cases
    (m : (Unit × P (fun _ : Option ι × Fin 2 => Empty)) →₀ ℕ) :
    (rename (manyPairJetRename ι) f).coeff m = 0 ∨
      ∃ n, (rename (manyPairJetRename ι) f).coeff m = f.coeff n := by
  by_cases h : (rename (manyPairJetRename ι) f).coeff m = 0
  · exact Or.inl h
  obtain ⟨n,rfl,_⟩ := coeff_rename_ne_zero _ _ _ h
  exact Or.inr ⟨n,manyPairJetRename_coeff f n⟩

theorem manyPairJetRename_ratio {ok : Prop}
    (a : Values (F:=F) (fun _ : Option ι × Fin 2 => Empty)) (ho : ok) :
    ratio (point ok a) ∘ manyPairJetRename ι =
      fun j => ![a.W j.1,a.W' j.1,a.B j.1] j.2 := by
  funext j
  rcases j with ⟨i,r⟩
  fin_cases r <;> simp [Function.comp,manyPairJetRename,w,w',b,ratio,point,denom,coord,ho]

theorem manyPairJetRename_eval (τ : L →+* F) {ok : Prop}
    (a : Values (F:=F) (fun _ : Option ι × Fin 2 => Empty)) (ho : ok) :
    eval (ratio (point ok a)) (MvPolynomial.map τ (rename (manyPairJetRename ι) f)) =
      eval (fun j => ![a.W j.1,a.W' j.1,a.B j.1] j.2) (MvPolynomial.map τ f) := by
  rw [map_rename,eval_rename,manyPairJetRename_ratio a ho]

#print axioms manyPairJetRename_injective
#print axioms manyPairJetRename_degree
#print axioms manyPairJetRename_coeff_cases
#print axioms manyPairJetRename_eval
end
end Q484.JointCrystal
