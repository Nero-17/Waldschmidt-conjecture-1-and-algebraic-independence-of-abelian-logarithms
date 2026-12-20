import Q484.CrystalFull.TransportTorsorSection21
namespace Q484.Crystal
universe u

theorem transportTorsorExact22 {R : Type u} {ι : Type*} [CommRing R] [Fintype ι]
    (d : ι → R) (hd : Ideal.span (Set.range d) = ⊤)
    (B : ι → Type u) (C : ι → ι → Type u) (T : ι → ι → ι → Type u)
    [∀ i, CommRing (B i)] [∀ i j, CommRing (C i j)] [∀ k i j, CommRing (T k i j)]
    [∀ i, Algebra R (B i)] [∀ i j, Algebra R (C i j)]
    [∀ i, IsLocalization.Away (d i) (B i)]
    [∀ k i, Algebra (B i) (C k i)] [∀ k i j, Algebra (C i j) (T k i j)]
    [∀ k i, IsLocalization.Away (algebraMap R (B i) (d k)) (C k i)]
    [∀ k i j, IsLocalization.Away (algebraMap R (C i j) (d k)) (T k i j)]
    (l : ∀ i j, B i →+* C i j)
    (hl : ∀ i j x, l i j (algebraMap R (B i) x) = algebraMap R (C i j) x)
    (hr : ∀ i j x, algebraMap (B j) (C i j) (algebraMap R (B j) x) = algebraMap R (C i j) x)
    (p : ∀ k i j, C k i →+* T k i j) (q : ∀ k i j, C k j →+* T k i j)
    (hp : ∀ k i j x, p k i j (algebraMap (B i) (C k i) x) =
      algebraMap (C i j) (T k i j) (l i j x))
    (hq : ∀ k i j x, q k i j (algebraMap (B j) (C k j) x) =
      algebraMap (C i j) (T k i j) (algebraMap (B j) (C i j) x))
    (square : ∀ k i j x, q k i j (l k j x) = p k i j (l k i x)) :
    (∀ b : ∀ i, B i, (∀ i j, algebraMap (B j) (C i j) (b j) - l i j (b i) = 0) ↔
      ∃! r : R, ∀ i, algebraMap R (B i) r = b i) ∧
    (∀ F : ∀ i j, C i j,
      (∀ k i j, q k i j (F k j) - p k i j (F k i) =
        algebraMap (C i j) (T k i j) (F i j)) ↔
      ∃ b : ∀ i, B i, ∀ i j, algebraMap (B j) (C i j) (b j) - l i j (b i) = F i j) := by
  constructor
  · intro b
    constructor
    · intro hb
      obtain ⟨a,ha,unique⟩ := transportTorsorSection21 d hd B C T l hl hr p q hp hq
        (fun _ _ => 0) (by intros; rw [map_zero,map_zero,map_zero,sub_zero])
      have hsum (i j : ι) :
          algebraMap (B j) (C i j) (b j + a j) - l i j (b i + a i) = 0 := by
        rw [map_add,map_add,sub_eq_zero,sub_eq_zero.mp (hb i j),sub_eq_zero.mp (ha i j)]
      simpa only [add_sub_cancel_right] using unique (fun i => b i + a i) hsum
    · rintro ⟨r,hr',_⟩ i j
      rw [← hr' j,← hr' i,hr,hl,sub_self]
  · intro F
    constructor
    · intro coc
      obtain ⟨b,hb,_⟩ := transportTorsorSection21 d hd B C T l hl hr p q hp hq F coc
      exact ⟨b,hb⟩
    · rintro ⟨b,hb⟩ k i j
      rw [← hb k j,← hb k i,← hb i j,map_sub,map_sub,map_sub,hq,hp,square]
      abel

#print axioms transportTorsorExact22
end Q484.Crystal
