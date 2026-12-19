import Q484.HeightFull.RankArchTorusRatio
namespace Q484.Height.MarkedUnit
variable {G B J K : Type} [AddCommGroup G] [AddCommGroup B] [Field K]

theorem rankArchTorusCharacterGood (good : J → G → Prop)
    (avoid : ∀ j (S : Finset G), S.card ≤ 4 → ∃ a, ∀ b ∈ S, good j (a+b))
    (f : J → G → K) (nz : ∀ j a, good j a → f j a ≠ 0)
    (law : ∀ j a b, good j a → good j b → good j (a+b) → f j (a+b) = f j a * f j b) :
    ∃ χ : J → G →+ Additive Kˣ, ∀ j a, good j a → ((χ j a).toMul : K) = f j a := by
  classical
  let u : J → G → Additive Kˣ := fun j a =>
    if h : good j a then Additive.ofMul (Units.mk0 (f j a) (nz j a h)) else 0
  have val (j : J) (a : G) (h : good j a) : ((u j a).toMul : K) = f j a := by
    simp [u,h]
  have add (j : J) (a b : G) (ha : good j a) (hb : good j b) (hab : good j (a+b)) :
      u j (a+b) = u j a + u j b := by
    apply Additive.toMul.injective
    apply Units.ext
    change ((u j (a+b)).toMul : K) = ((u j a).toMul : K) * ((u j b).toMul : K)
    rw [val j _ hab,val j _ ha,val j _ hb,law j a b ha hb hab]
  choose χ eq _ using fun j => rankArchTorusExtend (good j) (avoid j) (u j) (add j)
  exact ⟨χ,fun j a ha => by rw [eq j a ha,val j a ha]⟩

theorem rankArchTorusCharacter (row : J → G →+ B) (surj : ∀ j, Function.Surjective (row j))
    (h : 4 < Nat.card B) (f : J → G → K) (nz : ∀ j a, row j a ≠ 0 → f j a ≠ 0)
    (law : ∀ j a b, row j a ≠ 0 → row j b ≠ 0 → row j (a+b) ≠ 0 → f j (a+b) = f j a * f j b) :
    ∃ χ : J → G →+ Additive Kˣ, ∀ j a, row j a ≠ 0 → ((χ j a).toMul : K) = f j a :=
  rankArchTorusCharacterGood (fun j a => row j a ≠ 0)
    (fun j => rankArchTorusAvoid (row j) (surj j) h) f nz law
#print axioms rankArchTorusCharacterGood
#print axioms rankArchTorusCharacter
end Q484.Height.MarkedUnit
