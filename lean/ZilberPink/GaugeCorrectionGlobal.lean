import ZilberPink.GaugeCorrectionLoops
import ZilberPink.MUFlags

/-!
# A flat filtered correction on every fiber
-/

namespace ZilberPink.Coordinates.Variation

open Matrix Fuchsian
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {hs : M.Smooth} {z : X} (V : Variation M r)

def FlatOperation (b : X → Vec r → Vec r → Vec r) : Prop :=
  ∀ x y, ∀ γ : Path (M.point x) (M.point y), BracketMap (V.transportChange γ).l (b x) (b y)

private theorem exists_complex_end {T : Mat r}
    (h : ∀ e ∈ V.monodromyGroup z, Commute T e.l) :
    ∃ K : X → Mat r, ∀ x, ∀ γ : Path (M.point x) (M.point z),
      K x = (V.transportChange γ).reverse.act T := by
  letI := M.pathConnected_points
  let δ := fun x => PathConnectedSpace.somePath (M.point x) (M.point z)
  refine ⟨fun x => (V.transportChange (δ x)).reverse.act T,fun x γ => ?_⟩
  let η := (δ x).symm.trans γ
  have he := ((V.transportChange η).act_eq_self_iff_commute T).mpr (h _ ⟨η,rfl⟩)
  rw [show η = (δ x).symm.trans γ from rfl,transportChange_trans,RationalChange.comp_act,
    show V.transportChange (δ x).symm = (V.transportChange (δ x)).reverse from
      RationalChange.eq_of_left_eq (V.transportChange_symm_l _)] at he
  simpa only [RationalChange.reverse_act] using congrArg (V.transportChange γ).reverse.act he

private theorem step_transport {T : Mat r} (h : ∀ e ∈ V.monodromyGroup z, Commute T e.l)
    (ht : T.det ≠ 0) (hw : V.weight = 0) (hV : V.FullMonodromyLie hs z)
    {x : X} (γ : Path (M.point x) (M.point z)) (p : ℤ) :
    ((V.transportChange γ).reverse.act T).mulVec '' step V.label (V.H x x) p = step V.label (V.H x x) p := by
  have hh := (moving_hodge_uniqueness hw hw hV hV ht (fun δ => (h _ ⟨δ,rfl⟩).eq) γ p).2
  let e := V.transportChange γ
  have he (A B : Mat r) (S : Set (Vec r)) : (A*B).mulVec '' S = A.mulVec '' B.mulVec '' S := by
    rw [Set.image_image]
    exact Set.image_congr fun _ _ => (mulVec_mulVec ..).symm
  change (e.v*T*e.l).mulVec '' _ = _
  change T.mulVec '' step V.label (e.l * V.H x x) p = step V.label (e.l * V.H x x) p at hh
  rw [show step V.label (e.l * V.H x x) p = e.l.mulVec '' step V.label (V.H x x) p from columnSpace_mul ..] at hh
  rw [he,he,hh]
  exact e.reverse_image rfl

variable {V}

theorem MonodromySplit.correct_global_bracket (D : V.MonodromySplit hs z)
    {b : X → Vec D.s → Vec D.s → Vec D.s} (hb : D.moving.variation.FlatOperation b)
    {T : Mat D.s} (ht : T.det ≠ 0) (hk : BracketMap T (b z) (D.E.br ℂ)) :
    let W := D.moving.variation
    ∃ L : X → Mat D.s, (∀ x, (L x).det ≠ 0) ∧
      (∀ x y, ∀ γ : Path (M.point x) (M.point y), L y * (W.transportChange γ).l = (W.transportChange γ).l * L x) ∧
      (∀ x p, (L x).mulVec '' step W.label (W.H x x) p = step W.label (W.H x x) p) ∧
      ∀ x, BracketMap (L x) (D.E.br ℂ) (b x) := by
  let W := D.moving.variation
  obtain ⟨K,hn,he,hc⟩ := D.correct_flat_bracket ht hk (by rintro _ ⟨γ,rfl⟩; exact hb _ _ γ)
  obtain ⟨L,hL⟩ := W.exists_complex_end hc
  letI := M.pathConnected_points
  let δ := fun x => PathConnectedSpace.somePath (M.point x) (M.point z)
  refine ⟨L,fun x => ?_,fun x y γ => ?_,fun x p => ?_,fun x => ?_⟩
  · rw [hL x (δ x)]
    let e := W.transportChange (δ x)
    change (e.v * K * e.l).det ≠ 0
    rw [det_mul,det_mul]
    exact mul_ne_zero (mul_ne_zero e.reverse.det_left_ne_zero hn) e.det_left_ne_zero
  · let e := W.transportChange γ
    let f := W.transportChange (δ y)
    rw [hL x (γ.trans (δ y)),hL y (δ y),transportChange_trans]
    change f.v*K*f.l*e.l = e.l*((e.v*f.v)*K*(f.l*e.l))
    rw [mul_assoc,← mul_assoc e.l,← mul_assoc e.l,← mul_assoc e.l,e.lv,one_mul]
  · rw [hL x (δ x)]
    exact W.step_transport hc hn rfl D.fullLie (δ x) p
  rw [hL x (δ x)]
  let e := W.transportChange (δ x)
  change BracketMap (e.v*K*e.l) (D.E.br ℂ) (b x)
  rw [← inv_eq_right_inv e.lv]
  exact (((hb _ _ (δ x)).inv e.det_left_ne_zero).mul he).mul (D.transport_preserves_bracket (δ x))

end
end ZilberPink.Coordinates.Variation
