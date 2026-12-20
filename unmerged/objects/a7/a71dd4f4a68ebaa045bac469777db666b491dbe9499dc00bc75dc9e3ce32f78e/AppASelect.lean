import Q484.Unnumbered.AppABridge

namespace Q484.Tensor
open Q484.Stopping Submodule Module

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}

theorem sepSelectRows (a : Fin (n+1) → κ → ℤ)
    (h : ¬ LinearIndependent ℂ (fun i => integralForm ℂ (a i)))
    (s : Fin (n+1) → ℂ) :
    ∃ k ≤ n, ∃ (u : Fin k → Fin (n+1)) (c : Fin k → ℂ),
      LinearIndependent ℂ (fun i => integralForm ℂ (a (u i))) ∧
      ∀ j, ∑ i, c i * (a (u i) j : ℂ) = ∑ i, s i * (a i j : ℂ) := by
  let v := fun i => integralForm ℂ (a i)
  have hr : finrank ℂ (span ℂ (Set.range v)) ≤ n := by
    have h1 := finrank_range_le_card (R := ℂ) v
    have h2 : Fintype.card (Fin (n+1)) ≠ finrank ℂ (span ℂ (Set.range v)) :=
      fun he => h (linearIndependent_iff_card_eq_finrank_span.mpr he)
    change finrank ℂ (span ℂ (Set.range v)) ≤ Fintype.card (Fin (n+1)) at h1
    rw [Fintype.card_fin] at h1 h2
    omega
  obtain ⟨f,hf,hs,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range v)
  choose u hu using hf
  have hw : ∑ i, s i • v i ∈ span ℂ (Set.range f) := by
    rw [hs]
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨s,rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  refine ⟨_,hr,u,c,?_,?_⟩
  · change LinearIndependent ℂ (fun i => v (u i))
    simp_rw [hu]
    exact hi
  · intro j
    have he := LinearMap.congr_fun hc (Pi.single j 1)
    simp_rw [← hu] at he
    simpa [v,LinearMap.sum_apply,integralForm_apply,Pi.single_apply] using he


theorem sepOutside {k : ℕ} (a : Fin (n+1) → Option κ → ℤ)
    (X : Option κ → ℤ)
    (hx : integralForm ℂ X ∉ span ℂ (Set.range fun i => integralForm ℂ (a i)))
    (hxx : integralForm ℂ (Pi.single (none : Option κ) 1) ∈
      span ℂ (Set.range fun i => integralForm ℂ (a i)))
    (u : Fin k → Fin (n+1))
    (hi : LinearIndependent ℂ (fun i => integralForm ℂ (fun j => a (u i) (some j)))) :
    LinearIndependent ℂ (fun i => integralForm ℂ
      (Fin.cons (α := fun _ => κ → ℤ) (fun j => X (some j))
        (fun i j => a (u i) (some j)) i)) := by
  have he : (fun i => integralForm ℂ
      (Fin.cons (α := fun _ => κ → ℤ) (fun j => X (some j))
        (fun i j => a (u i) (some j)) i)) =
      Fin.cons (α := fun _ => (κ → ℂ) →ₗ[ℂ] ℂ)
        (integralForm ℂ (fun j => X (some j)))
        (fun i => integralForm ℂ (fun j => a (u i) (some j))) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [he]
  apply hi.finCons
  intro hm
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  apply hx
  let d := (X none : ℂ) - ∑ i, c i * (a (u i) none : ℂ)
  have eq : integralForm ℂ X =
      d • integralForm ℂ (Pi.single (none : Option κ) 1) +
        ∑ i, c i • integralForm ℂ (a (u i)) := by
    apply LinearMap.ext
    intro x
    have ht := LinearMap.congr_fun hc (fun j => x (some j))
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,integralForm_apply] at ht
    simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,integralForm_apply,Fintype.sum_option]
    simp only [Pi.single_eq_same,Pi.single_eq_of_ne (Option.some_ne_none _),
      Int.cast_one,Int.cast_zero,zero_mul,one_mul,Finset.sum_const_zero,add_zero,
      mul_add,Finset.sum_add_distrib]
    unfold d
    simp_rw [sub_mul,Finset.sum_mul,mul_assoc]
    linear_combination -ht
  rw [eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hxx)
    (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self (u i)))))

end Q484.Tensor
