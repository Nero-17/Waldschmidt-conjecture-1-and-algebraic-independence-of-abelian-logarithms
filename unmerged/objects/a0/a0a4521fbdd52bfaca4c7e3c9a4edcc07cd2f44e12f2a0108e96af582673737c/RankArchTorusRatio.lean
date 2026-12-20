import Q484.HeightFull.MarkedUnitOpenHomExtend

namespace Q484.Height.MarkedUnit
variable {G B T : Type} [AddCommGroup G] [AddCommGroup B] [AddCommGroup T]

theorem rankArchTorusAvoid (row : G →+ B) (surj : Function.Surjective row)
    (h : 4 < Nat.card B) (S : Finset G) (hs : S.card ≤ 4) :
    ∃ a, ∀ b ∈ S, row (a+b) ≠ 0 := by
  classical
  have ht : (S.image (fun b => -row b)).card < Nat.card B :=
    lt_of_le_of_lt (Finset.card_image_le.trans hs) h
  have hex : ∃ t : B, t ∉ S.image (fun b => -row b) := by
    by_contra! hall
    letI : Fintype B := ⟨S.image (fun b => -row b),hall⟩
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at ht
    exact ht.not_ge (Finset.card_le_card (fun t _ => hall t))
  obtain ⟨t,ht'⟩ := hex
  obtain ⟨a,rfl⟩ := surj t
  refine ⟨a, fun b hb he => ht' (Finset.mem_image.mpr ⟨b,hb,?_⟩)⟩
  rw [map_add] at he
  exact (eq_neg_of_add_eq_zero_left he).symm

theorem rankArchTorusExtend (good : G → Prop)
    (avoid : ∀ S : Finset G, S.card ≤ 4 → ∃ a, ∀ b ∈ S, good (a+b))
    (f : G → T)
    (law : ∀ x y, good x → good y → good (x+y) → f (x+y) = f x + f y) :
    ∃ χ : G →+ T, (∀ a, good a → χ a = f a) ∧
      ∀ a b, good b → good (a+b) → χ a = f (a+b) - f b := by
  classical
  have shift (x y w : G) : ∃ a, good a ∧ good (x+a) ∧ good (y+a) ∧ good (w+a) := by
    obtain ⟨a,ha⟩ := avoid {0,x,y,w} (by
      calc
        _ ≤ ({x,y,w} : Finset G).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({y,w} : Finset G).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
        _ ≤ ({w} : Finset G).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _
        _ = 4 := by simp)
    exact ⟨a,by simpa using ha 0 (by simp),by rw [add_comm]; exact ha x (by simp),
      by rw [add_comm]; exact ha y (by simp),by rw [add_comm]; exact ha w (by simp)⟩
  choose a ha using fun x => shift x x x
  let g := fun x => f (x+a x) - f (a x)
  have step (x u z : G) (hu : good u) (hxu : good (x+u))
      (hz : good z) (hxz : good (x+z)) (he : good (x+u+z)) :
      f (x+u) - f u = f (x+z) - f z := by
    have e := law (x+u) z hxu hz he
    rw [add_right_comm x u z] at he e
    rw [law _ _ hxz hu he] at e
    exact sub_eq_sub_iff_add_eq_add.mpr e.symm
  have val (x u : G) (hu : good u) (hx : good (x+u)) :
      g x = f (x+u) - f u := by
    obtain ⟨z,hz,hxz,h1,h2⟩ := shift x (x+a x) (x+u)
    exact (step x (a x) z (ha x).1 (ha x).2.1 hz hxz h1).trans
      (step x u z hu hx hz hxz h2).symm
  have add (x y : G) : g (x+y) = g x + g y := by
    obtain ⟨z,hz,hy,hxy,_⟩ := shift y (x+y) y
    rw [val _ _ hz hxy, val y _ hz hy, val x _ hy (by rw [← add_assoc]; exact hxy), add_assoc]
    abel
  refine ⟨AddMonoidHom.mk' g add, fun x hx => ?_,val⟩
  change f (x+a x) - f (a x) = f x
  rw [law x _ hx (ha x).1 (ha x).2.1,add_sub_cancel_right]

theorem rankArchTorusRatio (good : G → Prop)
    (avoid : ∀ S : Finset G, S.card ≤ 4 → ∃ a, ∀ b ∈ S, good (a+b))
    (y V : G → T) (m : G → G → T)
    (hy : ∀ a b, good a → good b → good (a+b) → y (a+b) = y a + y b + m a b)
    (hV : ∀ a b, good a → good b → good (a+b) → V (a+b) = V a + V b + m a b) :
    ∃ χ : G →+ T, (∀ a, good a → χ a = y a - V a) ∧
      ∀ a b, good b → good (a+b) → χ a = (y (a+b) - V (a+b)) - (y b - V b) := by
  apply rankArchTorusExtend good avoid (fun a => y a - V a)
  intro a b ha hb hab
  rw [hy a b ha hb hab,hV a b ha hb hab]
  abel

#print axioms rankArchTorusRatio
#print axioms rankArchTorusAvoid
#print axioms rankArchTorusExtend
end Q484.Height.MarkedUnit
