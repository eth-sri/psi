// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsymnormal;

import qsym.number : Rational;
import std.algorithm : min;

// A sum of weighted squares of centered Gaussian linear forms. Each row
// refers to the same underlying independent sources, including when a
// variable is reused or the sample mean is subtracted from every draw.
struct GaussianSquares {
    Rational[][] rows;
    Rational[] weights;

    // For row covariance K and positive diagonal weights W, the squared
    // norm has one scale per nonzero eigenvalue of sqrt(W) K sqrt(W).
    // Test for a common scale exactly on the similar rational matrix KW.
    // If (KW)^2 = s KW, its trace divided by s gives the degrees of freedom.
    bool projection(Rational[] variances, out Rational scale, out uint rank) {
        auto n = rows.length;
        if (!n || n > 32) return false;
        auto matrix = new Rational[][](n,n);
        Rational trace;
        foreach (i, a; rows) {
            if (weights[i] <= Rational(0)) return false;
            foreach (j, b; rows[0..i+1]) {
                Rational covariance;
                foreach (k; 0..min(a.length,b.length)) {
                    if (!a[k].zero && !b[k].zero) covariance = covariance + a[k]*b[k]*variances[k];
                }
                if (covariance.words > 64) return false;
                matrix[i][j] = covariance*weights[j];
                matrix[j][i] = covariance*weights[i];
            }
            trace = trace + matrix[i][i];
        }
        if (matrix[0][0].zero) return false;
        foreach (i; 0..n) foreach (j; 0..n) {
            Rational entry;
            foreach (k; 0..n) {
                if (!matrix[i][k].zero && !matrix[k][j].zero)
                    entry = entry + matrix[i][k]*matrix[k][j];
            }
            if (!i && !j) {
                scale = entry/matrix[0][0];
                if (scale <= Rational(0) || scale.words > 32) return false;
            } else if (entry != scale*matrix[i][j]) return false;
        }
        auto degrees = trace/scale;
        if (!degrees.small || degrees.integer < 1 || degrees.integer > cast(long)n) return false;
        rank = cast(uint)degrees.integer;
        return true;
    }
}
