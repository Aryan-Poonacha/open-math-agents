import OMAStatements.S_mo_299924

open scoped Manifold ContDiff
open Function

theorem OMA.solution : type_of% @OMA.S_mo_299924.main := by
  classical
  intro E F A B _ _ _ _ _ _ _ _ _ _ _ _ X Y _ _ _ _ hsX hsY hiX hiY f hf x
  let i : E →L[ℝ] A := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,A) (fun z : X => (z : A)) x
  let j : F →L[ℝ] B := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,B) (fun z : Y => (z : B)) (f x)
  let p : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x
  let e := LinearEquiv.ofInjective i.toLinearMap (hiX x)
  refine ⟨i.toLinearMap.range, j.toLinearMap.comp (p.toLinearMap.comp e.symm.toLinearMap), ?_⟩
  intro c d hx h0 hy k0 hc hc' hd hd'
  have ac : c.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) :=
    ⟨hc.mdifferentiableOn (by simp), hc'.mdifferentiableOn (by simp)⟩
  have ad : d.MDifferentiable 𝓘(ℝ,F) 𝓘(ℝ,F) :=
    ⟨hd.mdifferentiableOn (by simp), hd'.mdifferentiableOn (by simp)⟩
  rw [← h0, ← k0]
  let C : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm (c x)
  let D : F →L[ℝ] F := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) d (f x)
  let U : F →L[ℝ] F := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) d.symm (d (f x))
  have hC := ac.mdifferentiableAt_symm (c.map_source hx)
  have hU := ad.mdifferentiableAt_symm (d.map_source hy)
  have hD := ad.mdifferentiableAt hy
  have hF := hf.mdifferentiable (by simp) x
  have h1 (v : E) : fderiv ℝ (fun z : E => (c.symm z : A)) (c x) v = i (C v) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply_of_eq _ ((hsX.mdifferentiable (by simp)) x) hC (c.left_inv hx) v
  have h2 (v : F) : fderiv ℝ (fun z : F => (d.symm z : B)) (d (f x)) v = j (U v) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply_of_eq _ ((hsY.mdifferentiable (by simp)) (f x)) hU (d.left_inv hy) v
  have h3 (v : E) : fderiv ℝ (fun z : E => d (f (c.symm z))) (c x) v = D (p (C v)) := by
    rw [← mfderiv_eq_fderiv]
    exact (mfderiv_comp_apply_of_eq _ (hD.comp x hF) hC (c.left_inv hx) v).trans
      (mfderiv_comp_apply x hD hF (C v))
  have cancel (w : F) : U (D w) = w :=
    DFunLike.congr_fun (ad.symm_comp_deriv hy) w
  simp only [h1, h3]
  simp only [h2, cancel]
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨e (C v), by change (i (C v), j (p (e.symm (e (C v))))) = _; rw [e.symm_apply_apply]⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := ac.symm.mfderiv_surjective (c.map_source hx) (e.symm v)
    refine ⟨w, ?_⟩
    change (i (C w), j (p (C w))) = ((v : A), j (p (e.symm v)))
    change C w = e.symm v at hw
    rw [hw]
    exact Prod.ext (congrArg Subtype.val (e.apply_symm_apply v)) rfl
