import JKFullLabels

namespace Q484.JointCrystal

theorem vector_torsion_base_surjective (F : Type*) [Field F] [CharZero F]
    {V G B : Type*} [AddCommGroup V] [AddCommGroup G] [AddCommGroup B]
    (p : V →+ G) (onto : Function.Surjective p) [Module F p.ker]
    (n : ℕ) (hn : 0 < n) (π : G →+ B)
    (s : localTorsion n B →+ G) (split : ∀ b, π (s b) = b.val) :
    Function.Surjective (fun x : {x : V // n • x = 0} =>
      (⟨π (p x.val), by rw [← map_nsmul, ← map_nsmul, x.property, map_zero, map_zero]⟩ :
        {y : B // n • y = 0})) := by
  intro b
  let y : localTorsion n B := ⟨b.val, b.property⟩
  have hy : n • y = 0 := by
    apply Subtype.ext
    change n • b.val = 0
    exact b.property
  have hs : n • s y = 0 := by rw [← map_nsmul, hy, map_zero]
  obtain ⟨x, hx⟩ := (vectorTorsionEquiv F p onto n hn).surjective ⟨s y, hs⟩
  have hp : p x.val = s y := congrArg Subtype.val hx
  refine ⟨x, Subtype.ext ?_⟩
  change π (p x.val) = b.val
  rw [hp]
  exact split y

theorem full_torsion_base_label_surjective (F : Type*) [Field F] [CharZero F]
    {V G K B S T : Type*} [AddCommGroup V] [AddCommGroup G]
    [AddCommGroup K] [AddCommGroup B]
    (p : V →+ G) (onto : Function.Surjective p) [Module F p.ker]
    (n : ℕ) (hn : 0 < n) (ι : K →+ G) (π : G →+ B)
    (inj : Function.Injective ι)
    (exactness : ∀ g : G, π g = 0 ↔ ∃ k : K, ι k = g)
    (s : localTorsion n B →+ G) (split : ∀ b, π (s b) = b.val)
    (kernelLabel : {x : K // n • x = 0} ≃ S)
    (baseLabel : {x : B // n • x = 0} ≃ T) :
    Function.Surjective (fun x =>
      (fullTorsionLabels F p onto n hn ι π inj exactness s split kernelLabel baseLabel x).2) := by
  intro t
  obtain ⟨x, hx⟩ :=
    (fullTorsionLabels F p onto n hn ι π inj exactness s split kernelLabel baseLabel).surjective
      (kernelLabel ⟨0, by simp⟩, t)
  exact ⟨x, congrArg Prod.snd hx⟩

end Q484.JointCrystal
