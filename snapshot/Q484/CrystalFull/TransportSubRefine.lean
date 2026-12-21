import Q484.CrystalFull.TransportSubOpen
namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 3200000

noncomputable def transportSubRefine (R S : Subalgebra k K)
    (a b : S) (c d : R) (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0)
    (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (ea : R ⊔ S = transportOpen S (a:K))
    (ec : R ⊔ transportOpen S (b:K) = transportOpen R (c:K)) :
    transportSubH1 R S ≃ₗ[k] transportSubH1 (transportOpen R (d:K)) (transportOpen S (b:K)) := by
  let T := R ⊔ S
  let V := transportOpen S (b:K)
  let W := R ⊔ V
  let U := transportOpen R (d:K)
  let H := U ⊔ V
  have rt : R ≤ T := le_sup_left
  letI := transportAlg rt
  letI := transportBaseTower rt
  have st : S ≤ T := le_sup_right
  letI := transportAlg st
  letI := transportBaseTower st
  have sv : S ≤ V := le_sup_left
  letI := transportAlg sv
  letI := transportBaseTower sv
  have rwIncl : R ≤ W := le_sup_left
  letI := transportAlg rwIncl
  letI := transportBaseTower rwIncl
  have vw : V ≤ W := le_sup_right
  letI := transportAlg vw
  letI := transportBaseTower vw
  have sw : S ≤ W := sv.trans vw
  letI := transportAlg sw
  letI := transportBaseTower sw
  have tw : T ≤ W := sup_le rwIncl sw
  letI := transportAlg tw
  letI := transportBaseTower tw
  have ru : R ≤ U := le_sup_left
  letI := transportAlg ru
  letI := transportBaseTower ru
  have uh : U ≤ H := le_sup_left
  letI := transportAlg uh
  letI := transportBaseTower uh
  have vh : V ≤ H := le_sup_right
  letI := transportAlg vh
  letI := transportBaseTower vh
  have rh : R ≤ H := ru.trans uh
  letI := transportAlg rh
  letI := transportBaseTower rh
  have wh : W ≤ H := sup_le rh vh
  letI := transportAlg wh
  letI := transportBaseTower wh
  letI := transportSubTower rt tw
  letI := transportSubTower st tw
  letI := transportSubTower sv vw
  letI := transportSubTower vw wh
  letI := transportSubTower rwIncl wh
  letI := transportSubTower ru uh
  have ew := transport_sup_product S R a b na nb ((sup_comm S R).trans ea)
  have eh := transport_sup_product R V c d nc nd ec
  letI := transportSubAway st a na ea
  letI := transportSubAway sv b nb rfl
  letI := transportSubAway sw (a*b) (mul_ne_zero na nb) ((sup_comm R V).trans ew.1)
  letI := transportSubAway vw (algebraMap S V a)
    (fun h => na (Subtype.ext (congrArg (fun x : V => x.val) h))) ((sup_comm R V).trans ew.2)
  letI := transportSubAway rwIncl c nc ec
  letI := transportSubAway ru d nd rfl
  letI := transportSubAway rh (c*d) (mul_ne_zero nc nd) eh.1
  letI := transportSubAway uh (algebraMap R U c)
    (fun h => nc (Subtype.ext (congrArg (fun x : U => x.val) h))) eh.2
  exact transportDoubleRefine k R S T V W U H a b c d hab hcd

end Q484.Crystal
