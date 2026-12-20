import Q484.CrystalFull.TransportDoubleMatrixMap
namespace Q484.Crystal
universe u
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {R B C T V S U H : Type u}
  [CommRing R] [CommRing B] [CommRing C] [CommRing T] [CommRing V] [CommRing S]
  [CommRing U] [CommRing H]
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R V] [Algebra R S]
  [Algebra R U] [Algebra R H]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra B S] [Algebra C S] [Algebra V S] [Algebra T S] [Algebra C V]
  [IsScalarTower R B S] [IsScalarTower R C S] [IsScalarTower R V S]
  [IsScalarTower R T S] [IsScalarTower R C V]
  [IsScalarTower B T S] [IsScalarTower C T S] [IsScalarTower C V S]
  [Algebra V H] [Algebra B H] [Algebra U H] [Algebra S H] [Algebra B U]
  [IsScalarTower R V H] [IsScalarTower R B H] [IsScalarTower R U H]
  [IsScalarTower R S H] [IsScalarTower R B U]
  [IsScalarTower V S H] [IsScalarTower B S H] [IsScalarTower B U H]
  (a b : C) (c d : B)
  [IsLocalization.Away a T] [IsLocalization.Away b V]
  [IsLocalization.Away (a*b) S] [IsLocalization.Away (algebraMap C V a) S]
  [IsLocalization.Away c S] [IsLocalization.Away d U]
  [IsLocalization.Away (c*d) H] [IsLocalization.Away (algebraMap B U c) H]
  {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z] [Algebra R X] [Algebra R Y] [Algebra R Z] [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]
variable {R' B' C' T' V' S' U' H' : Type u}
  [CommRing R'] [CommRing B'] [CommRing C'] [CommRing T'] [CommRing V'] [CommRing S']
  [CommRing U'] [CommRing H']
  [Algebra R' B'] [Algebra R' C'] [Algebra R' T'] [Algebra R' V'] [Algebra R' S']
  [Algebra R' U'] [Algebra R' H']
  [Algebra B' T'] [Algebra C' T'] [IsScalarTower R' B' T'] [IsScalarTower R' C' T']
  [Algebra B' S'] [Algebra C' S'] [Algebra V' S'] [Algebra T' S'] [Algebra C' V']
  [IsScalarTower R' B' S'] [IsScalarTower R' C' S'] [IsScalarTower R' V' S']
  [IsScalarTower R' T' S'] [IsScalarTower R' C' V']
  [IsScalarTower B' T' S'] [IsScalarTower C' T' S'] [IsScalarTower C' V' S']
  [Algebra V' H'] [Algebra B' H'] [Algebra U' H'] [Algebra S' H'] [Algebra B' U']
  [IsScalarTower R' V' H'] [IsScalarTower R' B' H'] [IsScalarTower R' U' H']
  [IsScalarTower R' S' H'] [IsScalarTower R' B' U']
  [IsScalarTower V' S' H'] [IsScalarTower B' S' H'] [IsScalarTower B' U' H']
  (a' b' : C') (c' d' : B')
  [IsLocalization.Away a' T'] [IsLocalization.Away b' V']
  [IsLocalization.Away (a'*b') S'] [IsLocalization.Away (algebraMap C' V' a') S']
  [IsLocalization.Away c' S'] [IsLocalization.Away d' U']
  [IsLocalization.Away (c'*d') H'] [IsLocalization.Away (algebraMap B' U' c') H']
  {X' Y' Z' : Type u} [CommRing X'] [CommRing Y'] [CommRing Z'] [Algebra R' X'] [Algebra R' Y'] [Algebra R' Z'] [Algebra X' Z'] [Algebra Y' Z'] [IsScalarTower R' X' Z'] [IsScalarTower R' Y' Z']
variable [Algebra R R']
  [Algebra R X'] [Algebra R Y'] [Algebra R Z'] [Algebra R B'] [Algebra R C'] [Algebra R T']
  [Algebra R U'] [Algebra R V'] [Algebra R H']
  [IsScalarTower R R' X'] [IsScalarTower R R' Y'] [IsScalarTower R R' Z']
  [IsScalarTower R R' B'] [IsScalarTower R R' C'] [IsScalarTower R R' T']
  [IsScalarTower R R' U'] [IsScalarTower R R' V'] [IsScalarTower R R' H']

theorem transport_double_matrix_finite
    (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hab' : IsCoprime a' b') (hcd' : IsCoprime c' d')
    (f : X →ₐ[R] U) (g : Y →ₐ[R] V) (h : Z →ₐ[R] H)
    (hf : ∀ x, h (algebraMap X Z x) = algebraMap U H (f x))
    (hg : ∀ y, h (algebraMap Y Z y) = algebraMap V H (g y))
    (f' : X' →ₐ[R'] U') (g' : Y' →ₐ[R'] V') (h' : Z' →ₐ[R'] H')
    (hf' : ∀ x, h' (algebraMap X' Z' x) = algebraMap U' H' (f' x))
    (hg' : ∀ y, h' (algebraMap Y' Z' y) = algebraMap V' H' (g' y))
    (i : X →ₐ[R] X') (j : Y →ₐ[R] Y') (k : Z →ₐ[R] Z')
    (l : B →ₐ[R] B') (m : C →ₐ[R] C') (n : T →ₐ[R] T')
    (p : U →ₐ[R] U') (q : V →ₐ[R] V') (t : H →ₐ[R] H')
    (hi : ∀ x, k (algebraMap X Z x) = algebraMap X' Z' (i x))
    (hj : ∀ y, k (algebraMap Y Z y) = algebraMap Y' Z' (j y))
    (hl : ∀ x, n (algebraMap B T x) = algebraMap B' T' (l x))
    (hm : ∀ y, n (algebraMap C T y) = algebraMap C' T' (m y))
    (hp : ∀ x, t (algebraMap U H x) = algebraMap U' H' (p x))
    (hq : ∀ y, t (algebraMap V H y) = algebraMap V' H' (q y))
    (sf : ∀ x, f' (i x) = p (f x)) (sg : ∀ y, g' (j y) = q (g y))
    (sh : ∀ z, h' (k z) = t (h z))
    (sl : ∀ x, algebraMap B' U' (l x) = p (algebraMap B U x))
    (sm : ∀ y, algebraMap C' V' (m y) = q (algebraMap C V y))
    (sn : ∀ z, algebraMap S' H' (algebraMap T' S' (n z)) = t (algebraMap S H (algebraMap T S z)))
    (P : (R × R) ≃ₗ[R] (curveCech R X Y Z).homology)
    (Q : (R × R) ≃ₗ[R] (curveCech R B C T).homology)
    (P' : (R' × R') ≃ₗ[R'] (curveCech R' X' Y' Z').homology)
    (Q' : (R' × R') ≃ₗ[R'] (curveCech R' B' C' T').homology)
    (ip : ∀ x, traceScalarHomologyOfMaps R' i j k hi hj (P x) = P' (algebraMap R R' x.1,algebraMap R R' x.2))
    (jq : ∀ x, traceScalarHomologyOfMaps R' l m n hl hm (Q x) = Q' (algebraMap R R' x.1,algebraMap R R' x.2)) :
    (transportLiftMatrix P Q (transportDoublePull R B C T V S U H a b c d hab hcd f g h hf hg)).map
        (algebraMap R R') =
      transportLiftMatrix P' (Q'.trans (transportDoubleRefine R' B' C' T' V' S' U' H' a' b' c' d' hab' hcd'))
        ((transportPureCover f' g' h' hf' hg').homologyMap PUnit.unit PUnit.unit) := by
  unfold transportDoublePull
  rw [transport_double_pure_eq]
  refine transport_double_lift_matrix_map P Q P' Q' _ _ _ _ _ _ (traceScalarHomologyOfMaps R' p q t hp hq)
    ip jq ?_ (transport_double_cover_map f g h hf hg f' g' h' hf' hg' p q t i j k hp hq hi hj sf sg sh)
  intro x
  simp only [← LinearEquiv.coe_coe,← transport_double_cover_eq]
  unfold transportDoubleCover
  exact transport_double_cover_map _ _ _ _ _ _ _ _ _ _ p q t l m n hp hq hl hm sl sm sn x

#print axioms transport_double_matrix_finite
end Q484.Crystal
