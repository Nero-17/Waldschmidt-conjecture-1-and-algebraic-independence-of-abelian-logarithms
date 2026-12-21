import Mathlib

namespace Q484.Crystal.NeroFirstCopy

theorem firstPeriodMark {G V Y : Type*} [AddCommGroup G] [AddCommGroup V] [AddCommGroup Y]
    (q : G →+ V) (β : G →+ Y) (sq : Function.Surjective q)
    (sb : Function.Surjective β) (hk : q.ker = β.ker) :
    ∃! e : V ≃+ Y, ∀ x, e (q x) = β x := by
  classical
  choose r hr using sq
  have iff (x y : G) : q x = q y ↔ β x = β y := by
    have h : x - y ∈ q.ker ↔ x - y ∈ β.ker := by rw [hk]
    simpa only [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] using h
  let f : V →+ Y :=
    { toFun := fun v => β (r v)
      map_zero' := by
        rw [← map_zero β]
        exact (iff _ _).mp (by rw [hr, map_zero])
      map_add' := by
        intro v w
        rw [← map_add]
        exact (iff _ _).mp (by rw [hr, map_add, hr, hr]) }
  have hf (x : G) : f (q x) = β x := (iff (r (q x)) x).mp (hr _)
  have bij : Function.Bijective f := by
    constructor
    · intro v w h
      simpa only [hr] using (iff (r v) (r w)).mpr h
    · intro y
      obtain ⟨x,rfl⟩ := sb y
      exact ⟨q x,hf x⟩
  refine ⟨AddEquiv.ofBijective f bij,hf,?_⟩
  intro e he
  apply AddEquiv.ext
  intro v
  exact (congrArg e (hr v).symm).trans ((he (r v)).trans
    ((hf (r v)).symm.trans (congrArg f (hr v))))

theorem firstPeriodMarkFour {G Y : Type*} [AddCommGroup G] [AddCommGroup Y]
    {V : Fin 4 → Type*} [∀ i, AddCommGroup (V i)]
    (q : ∀ i, G →+ V i) (β : Fin 4 → G →+ Y) (sq : ∀ i, Function.Surjective (q i))
    (sb : ∀ i, Function.Surjective (β i)) (hk : ∀ i, (q i).ker = (β i).ker) :
    ∃! e : ∀ i, V i ≃+ Y, ∀ i x, e i (q i x) = β i x := by
  have h := fun i => firstPeriodMark (q i) (β i) (sq i) (sb i) (hk i)
  choose e he using fun i => (h i).exists
  exact ⟨e,he,fun e' he' => funext fun i => (h i).unique (he' i) (he i)⟩

#print axioms firstPeriodMarkFour
end Q484.Crystal.NeroFirstCopy
