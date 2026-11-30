-- Modified from lsernau/grh-lean, compact edition (commit 72fead10), Apache-2.0: comments removed, and only whitespace, `;`, `( )`, `{ }` blocks, `λ` for `fun` and `(x : _)` binders were changed. See NOTICE.
import Statements import New.Data.DataExist import New.Endgame.LongForms open DirichletCharacter Real Finset Filter Data Parameters ZMod Module
lemma star_inequality{P}{D:Data P}:D.m*D.remainder≤D.logB^2*D.budget:=
  D.exists_family_covolumeSq_le.elim λn⟨y,i,big,⟨δ,index,I⟩,short⟩↦by
  have d0:(0:ℝ)<D.rowDim:=mod_cast D.finrank_rows_ne_zero.pos
  set d:=(D.rowDim:ℝ)
  set L:=D.logB*D.budget
  set h:=D.mainHeight-D.m*D.remainder+L with def_h
  have crude:-h≤D.b^2*D.x^99:=by
    grw[def_h,←abs_mainHeight_add_remainder_le,←neg_le_abs,←le_abs_self,
      ←(HasLogBound.pos D:0<L)]
    simp
  have both:d*(D.mainHeight-3*L)≤d*(D.mainHeight-D.m*D.remainder+L+4*
    D.x^99+10*log (1+D.b^2)*D.budget):=calc
    _≤d*h+(d-n)*-h+2*δ:=(integral_forms_long i big I short).trans_eq (by ring)
    _≤d*h+4/D.b^2*d*(D.b^2*D.x^99)+2*
      (5*d*log (1+D.b^2)*D.budget):=by
      grw[crude,index,show d-n≤4/D.b^2*d by linarith]
      exact sub_nonneg.2 (mod_cast Fintype.card_fin n▸i.fintype_card_le_finrank:(n:ℝ)≤
        D.rowDim)
    _=_:=by rw[def_h];field[exp_ne_zero]
  calc D.m*D.remainder≤4*L+4*D.x^99+10*log (1+D.b^2)*D.budget:=by
        linarith[le_of_mul_le_mul_left both d0]
    _≤_:=D.le_of_hasLogBound
lemma eventually_primeError_le_rpow(P:Parameters){ε:ℝ}(h:0<ε/6∧ε<1/100):
    ∀ᶠx in atTop,primeError P.d P.N₀ x≤x^(8*ε+2⁻¹-1):=by
  filter_upwards[h.elim (exists_data P),tendsto_log_atTop.const_mul_atTop (r:=1e6) (by bound)
    ((isPolar_primeError PrimeSevenModEight.mod_eight (P.coprime_N₁_d
    0).coprime_mul_right).exists_window_sub_mul_le (isPolar_primeError PrimeSevenModEight.mod_eight
    P.d.coprime_one_left))]with x⟨D,_,_,l,e,H'⟩W
  subst x;simp only[log_exp,Set.mem_preimage,←exp_mul]at*
  obtain:=D.hasLogLower_of_le H',D.scale
  obtain⟨u,⟨a,b⟩,w⟩:=W (towerDeg D.s/#D.thick) ⟨by bound,D.le_of_hasLogBound⟩
  let D':={D with logX₁:=u,scale:=by grw[b,l]<;>grind}
  have:=D'.hasLogLower_of_le H'
  calc primeError P.d P.N₀ D.x=D'.m*D'.remainder/D'.m/D'.a/#D.thick+(primeError P.d P.N₀
      D'.x₁-towerDeg D.s/#D.thick*primeError P.d 1 D'.x₁):=by simp[remainder_eq,tops,
      card_placeClass_eq,field,HasLogBound.pos D',ne_of_gt]
    _≤D'.logB^2*D'.budget/D'.m/D'.a/#D.thick+exp
      (-(1e6*D.logX)):=by grw[star_inequality,w]
    _≤_:=D'.le_of_hasLogBound (by grind)lemma New.grh:DirichletLNonvanishingRightOfHalf:=λq _ χ ρ hρ pole zero↦by set ε:=(ρ.re⊓1-2⁻¹)/51;(have induced:entireL (χ.changeLevel (dvd_mul_left q 18480)) ρ=0:=by rw[entireL];grind[LFunction_changeLevel,changeLevel_eq_one_iff]);refine entireL_ne_zero_of_primeError_le (β:=8*ε+2⁻¹) (by grind) (.of_mul_eq_one (9240*q-1) (by grind[natCast_self (18480*q)]):IsUnit (9240*q-1:ZMod (_*q))) (λd h↦?_) ρ (by grind) _ induced;let P:=mk _ d ⟨q,rfl⟩ d.2 (by simp[←natCast_eq_zero_iff,h];norm_cast;simp[↓natCast_eq_zero_iff,←mul_assoc,mul_dvd_mul_iff_right]);exact⟨⟨P.instHeegD.2,(P.coprime_N₁_d 0).coprime_mul_right⟩,eventually_primeError_le_rpow P (by grind)⟩lemma New.zeros_on_line(h:DirichletLNonvanishingRightOfHalf):DirichletLZerosOnLine:=λN _↦by grind[h N,Complex.one_re,Complex.sub_re,→LFunction_one_sub_eq_zero,Complex.ext_iff,DirichletCharacter.gammaFactor,Complex.Gammaℝ_ne_zero_of_re_pos]lemma New.zeta_zeros_on_line(h:DirichletLNonvanishingRightOfHalf):RiemannZetaZerosOnLine:=λs↦by obtain _:=h 1 1 s,h 1 1 (1-s),@Nat.or_exists_add_one,riemannZeta_zero;simp_all;grind[riemannZeta_def_of_ne_zero,completedRiemannZeta_one_sub,Complex.Gammaℝ_eq_zero_iff]
