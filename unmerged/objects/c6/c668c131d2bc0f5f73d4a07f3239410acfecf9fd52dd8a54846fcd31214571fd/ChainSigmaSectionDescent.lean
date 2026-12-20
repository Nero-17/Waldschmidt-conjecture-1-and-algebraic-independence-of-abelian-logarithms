import Q484.SingleCrystal.WindowBettiPoint
namespace Q484.JointCrystal
noncomputable section
variable {F L A B T V : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup T] [AddCommGroup V]
theorem chainSigmaFixedUnit (x : Lˣ) (fix : ∀ g : L ≃ₐ[F] L, g (x : L) = x) :
    ∃ a : Fˣ, Units.map (algebraMap F L).toMonoidHom a = x := by
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (x : L)).mpr fix
  have hn : a ≠ 0 := by
    intro h
    rw [h,map_zero] at ha
    exact x.ne_zero ha.symm
  exact ⟨Units.mk0 a hn, Units.ext ha⟩
theorem chainSigmaSectionDescent
    (p : T →+ A) (κ : p.ker ≃+ Additive Fˣ) (sur : Function.Surjective p)
    (P : V →+ B) (k : P.ker ≃+ Additive Lˣ) (r : B → V) (hr : ∀ a, P (r a) = a)
    (e : A →+ B) (tr : T →+ V) (comm : ∀ y, P (tr y) = e (p y))
    (ker : ∀ a, tr (κ.symm (Additive.ofMul a)).val =
      (k.symm (Additive.ofMul (Units.map (algebraMap F L).toMonoidHom a))).val)
    (action : (L ≃ₐ[F] L) → V →+ V)
    (fixed : ∀ g y, action g (tr y) = tr y)
    (fixr : ∀ g a, action g (r (e a)) = r (e a))
    (fixk : ∀ g (x : P.ker), action g x.val = x.val → g ((k x).toMul : L) = (k x).toMul) :
    ∃ s : A → T, (∀ a, p (s a) = a) ∧ ∀ a, tr (s a) = r (e a) := by
  have one (a : A) : ∃ y, p y = a ∧ tr y = r (e a) := by
    obtain ⟨y,hy⟩ := sur a
    let x : P.ker := ⟨r (e a) - tr y, by
      change P _ = 0
      rw [map_sub,hr,comm,hy,sub_self]⟩
    obtain ⟨v,hv⟩ := chainSigmaFixedUnit (F:=F) (k x).toMul (fun g =>
      fixk g x (by change action g (r (e a) - tr y) = _; rw [map_sub,fixr,fixed]))
    refine ⟨(κ.symm (Additive.ofMul v)).val + y,?_,?_⟩
    · rw [map_add,show p (κ.symm (Additive.ofMul v)).val = 0 from (κ.symm _).property,hy,zero_add]
    · rw [map_add,ker,hv]
      change (k.symm (k x)).val + tr y = _
      rw [AddEquiv.symm_apply_apply]
      exact sub_add_cancel _ _
  choose s hs ht using one
  exact ⟨s,hs,ht⟩
#print axioms chainSigmaSectionDescent
end
end Q484.JointCrystal
