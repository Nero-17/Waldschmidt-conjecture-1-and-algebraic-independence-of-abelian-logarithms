import Q484.Unnumbered.SampleFull

namespace Q484.Tensor
open Q484.Stopping

theorem sepSixDimension {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (e : Option κ ≃ Fin 3 × Fin 3) (a : Fin (n+1) → Option κ → ℤ)
    (hi : LinearIndependent ℂ (fun i => integralForm ℂ (a i)))
    (ho : integralForm ℂ (Pi.single (none : Option κ) 1) ∉
      Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i)) ∨
      ∃ t, integralForm ℂ (sampleFive e t) ∉
      Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i))) :
    n ≤ 7 := by
  obtain ⟨X,hX⟩ : ∃ X : Option κ → ℤ, integralForm ℂ X ∉
      Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i)) := by
    rcases ho with h|⟨t,h⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  have h : LinearIndependent ℂ (fun i => integralForm ℂ
      (Fin.cons (α := fun _ => Option κ → ℤ) X a i)) := by
    convert hi.finCons hX using 1
    funext i
    cases i using Fin.cases <;> rfl
  obtain ⟨u,_⟩ := integralForm_column_basis _ h
  have hc := Fintype.card_le_of_injective (fun i => e (u i)) (e.injective.comp u.injective)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hc
  omega

theorem sepSixPrice {G : Type*} [AddCommGroup G] [Finite G] {n B m : ℕ}
    (S : AddSubgroup G) (g : G ≃+ G) (T : AddSubgroup G)
    (hm : S.index = m)
    (hb : B^(n+1) ≤ (S.map g.toAddMonoidHom ⊔ T).index) :
    (B : ℝ)^(n+1) ≤ m := by
  have hd : (S.map g.toAddMonoidHom ⊔ T).index ∣ (S.map g.toAddMonoidHom).index :=
    AddSubgroup.index_dvd_of_le le_sup_left
  have he : (S.map g.toAddMonoidHom).index = S.index := S.index_map_equiv g
  rw [he] at hd
  have hp : 0 < S.index := Nat.pos_of_ne_zero (S.index_ne_zero_of_finite)
  exact_mod_cast (hb.trans (Nat.le_of_dvd hp hd)).trans_eq hm

#print axioms sepSixDimension
#print axioms sepSixPrice
end Q484.Tensor
