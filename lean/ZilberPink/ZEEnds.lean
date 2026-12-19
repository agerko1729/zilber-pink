import ZilberPink.ZEPeripheral
import ZilberPink.YXGroup

/-!
# Trivializations with peripheral transition

The same transition works for every circle inside
the end. A single lifted circle at one radius
suffices to prescribe the label.
-/

namespace ZilberPink.Energy.Hermitian

open Set EndAngle

variable {F Ω : Type*} [TopologicalSpace Ω] {X : FlatCover F Ω}
    {p : ℂ} {U : Set ℂ} {r R : ℝ} {a b : F} {q : Ω}

theorem around_finite (hr : 0 < r) (hr' : r < R) (t : ℝ) : around p r t ∈ finiteEnd p R := by
  change 0 < ‖around p r t - p‖ ∧ ‖around p r t - p‖ < R
  rw [around_norm p hr]
  exact ⟨hr,hr'⟩

theorem around_infinity (hR : 0 < R) (hr : R < r) (t : ℝ) : around 0 r t ∈ infinityEnd R := by
  have h := around_norm 0 (hR.trans hr) t
  rw [sub_zero] at h
  exact hr.trans_eq h.symm

theorem exists_finiteEndSheets (hR : 0 < R) (hU : finiteEnd p R ⊆ X.base) :
    ∃ D : EndSheets X p (finiteEnd p R), ∀ r, 0 < r → r < R → PeripheralLoop X p r D.a := by
  obtain ⟨D,hd⟩ := (finite_geometry p hR).exists_sheets hU
  exact ⟨D,fun r hr hr' => hd.peripheral hr (around_finite hr hr')⟩

theorem exists_infinityEndSheets (hR : 0 < R) (hU : infinityEnd R ⊆ X.base) :
    ∃ D : EndSheets X 0 (infinityEnd R), ∀ r, R < r → PeripheralLoop X 0 r D.a := by
  obtain ⟨D,hd⟩ := (infinity_geometry hR).exists_sheets hU
  exact ⟨D,fun r hr => hd.peripheral (hR.trans hr) (around_infinity hR hr)⟩

theorem PeripheralLoopAt.start (ha : PeripheralLoopAt X p r q a) : X.z q = around p r 0 := by
  obtain ⟨γ,hγ⟩ := ha
  exact (congrArg X.z γ.source.symm).trans (hγ 0)

variable [Group F]

theorem PeripheralLoopAt.unique (ha : PeripheralLoopAt X p r q a) (hd : RightDeck X)
    (hb : PeripheralLoopAt X p r q b) : a = b := by
  obtain ⟨γ,hγ⟩ := ha
  obtain ⟨δ,hδ⟩ := hb
  have he := X.cover.eq_of_comp_eq γ.continuous δ.continuous
    (funext fun t => Subtype.ext ((hγ t).trans (hδ t).symm)) 0 (γ.source.trans δ.source.symm)
  exact hd.free q (γ.target.symm.trans ((congrFun he 1).trans δ.target))

theorem EndAngle.Geometry.sheets_of_peripheral (h : Geometry p U) (hd : RightDeck X) (hu : U ⊆ X.base)
    (hr : 0 < r) (hm : ∀ t, around p r t ∈ U) (ha : PeripheralLoop X p r a) :
    ∃ D : EndSheets X p U, D.Standard ∧ D.a = a := by
  obtain ⟨q,hq⟩ := ha
  have hn : X.z q ∈ piece U p (lobe 1) := by rw [hq.start]; exact ⟨hm _,around_upper p hr⟩
  obtain ⟨D,hD,hS⟩ := h.exists_sheets_at hu hn
  have hb := hD.peripheralAt hr hm
  rw [← hq.start,hS] at hb
  exact ⟨D,hD,hb.unique hd hq⟩

theorem finiteEndSheets_of_peripheral (hd : RightDeck X) (hU : finiteEnd p R ⊆ X.base)
    (hr : 0 < r) (hr' : r < R) (ha : PeripheralLoop X p r a) :
    ∃ D : EndSheets X p (finiteEnd p R), D.a = a := by
  obtain ⟨D,_,he⟩ := (finite_geometry p (hr.trans hr')).sheets_of_peripheral hd hU hr (around_finite hr hr') ha
  exact ⟨D,he⟩

theorem infinityEndSheets_of_peripheral (hd : RightDeck X) (hR : 0 < R) (hU : infinityEnd R ⊆ X.base)
    (hr : R < r) (ha : PeripheralLoop X 0 r a) :
    ∃ D : EndSheets X 0 (infinityEnd R), D.a = a := by
  obtain ⟨D,_,he⟩ := (infinity_geometry hR).sheets_of_peripheral hd hU (hR.trans hr) (around_infinity hR hr) ha
  exact ⟨D,he⟩

end ZilberPink.Energy.Hermitian
