import Q484.HeightFull.RankArchTorusAxis
namespace Q484.Height
theorem rankArchTorusInvariant {G H X D C T B K F : Type} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup X] [AddCommGroup D] [AddCommGroup T] [AddCommGroup B] [Field F]
    {N : ℕ} (tower : G →+ H) (inc : (C → Additive Fˣ) →+ H) (proj : H →+ X)
    (onto : Function.Surjective (torsionProjection N tower))
    (zero : ∀ v, proj (inc v) = 0)
    (base : killedBy N X ≃+ D) (root : killedBy N (Additive Fˣ) ≃+ ZMod N)
    (basis : killedBy N G ≃+ D × (C → ZMod N))
    (betti : ∀ z, (basis z).1 = base (torsionProjection N proj (torsionProjection N tower z)))
    (ktor : ∀ z w, torsionProjection N tower z = torsionProjection N inc w →
      (basis z).2 = coordinateKilledBy N C root w)
    (row : C → G →+ B) (axisRow : ∀ b j, row j (basis.symm (0,b)).val = 0)
    (vec : C → H →+ T) (axis : ∀ j v, vec j (inc v) = 0)
    (V : C → G → K) (initialH : C → T → K)
    (value : ∀ j a, row j a ≠ 0 → V j a = initialH j (vec j (tower a)))
    (b : C → ZMod N) (j : C) (a : G) (ha : row j a ≠ 0) :
    V j ((basis.symm (0,b)).val+a) = V j a := by
  have good : row j ((basis.symm (0,b)).val+a) ≠ 0 := by
    rw [map_add,axisRow,zero_add]
    exact ha
  rw [value j _ good,value j _ ha,map_add,map_add]
  let w := (coordinateKilledBy N C root).symm b
  obtain ⟨z,hz⟩ := onto (torsionProjection N inc w)
  have eq : basis z = (0,b) := by
    apply Prod.ext
    · have h : torsionProjection N proj (torsionProjection N inc w) = 0 :=
        Subtype.ext (zero w.val)
      rw [betti,hz,h,map_zero]
    · rw [ktor z w hz]
      exact (coordinateKilledBy N C root).apply_symm_apply b
  have he : tower z.val = inc w.val := congrArg Subtype.val hz
  rw [← eq, AddEquiv.symm_apply_apply,he,axis,zero_add]
#print axioms rankArchTorusInvariant
end Q484.Height
